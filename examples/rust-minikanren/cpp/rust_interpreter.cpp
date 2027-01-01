#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <variant>
#include <vector>

namespace rust_subset {

struct Token {
    enum class Kind { End, Identifier, Integer, Symbol } kind;
    std::string text;
    std::int64_t integer = 0;
};

class Lexer {
public:
    explicit Lexer(std::string source) : source_(std::move(source)) {}

    std::vector<Token> run() {
        std::vector<Token> tokens;
        while (true) {
            skipSpaceAndComments();
            if (atEnd()) {
                tokens.push_back({Token::Kind::End, ""});
                return tokens;
            }
            char c = source_[position_];
            if (isIdentifierStart(c)) {
                tokens.push_back(identifier());
            } else if (c >= '0' && c <= '9') {
                tokens.push_back(integer());
            } else {
                tokens.push_back(symbol());
            }
        }
    }

private:
    bool atEnd() const { return position_ >= source_.size(); }

    static bool isIdentifierStart(char c) {
        return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
    }

    static bool isIdentifierPart(char c) {
        return isIdentifierStart(c) || (c >= '0' && c <= '9');
    }

    void skipSpaceAndComments() {
        while (!atEnd()) {
            if (source_[position_] == '/' && position_ + 1 < source_.size()
                    && source_[position_ + 1] == '/') {
                position_ += 2;
                while (!atEnd() && source_[position_] != '\n') {
                    ++position_;
                }
            } else if (source_[position_] == ' ' || source_[position_] == '\n'
                    || source_[position_] == '\r' || source_[position_] == '\t') {
                ++position_;
            } else {
                return;
            }
        }
    }

    Token identifier() {
        std::size_t start = position_++;
        while (!atEnd() && isIdentifierPart(source_[position_])) {
            ++position_;
        }
        return {Token::Kind::Identifier, source_.substr(start, position_ - start)};
    }

    Token integer() {
        std::size_t start = position_++;
        while (!atEnd() && source_[position_] >= '0' && source_[position_] <= '9') {
            ++position_;
        }
        std::string text = source_.substr(start, position_ - start);
        return {Token::Kind::Integer, text, std::stoll(text)};
    }

    Token symbol() {
        if (position_ + 1 < source_.size()) {
            std::string two = source_.substr(position_, 2);
            if (two == "==" || two == "!=" || two == "<=" || two == ">=") {
                position_ += 2;
                return {Token::Kind::Symbol, two};
            }
        }
        return {Token::Kind::Symbol, std::string(1, source_[position_++])};
    }

    std::string source_;
    std::size_t position_ = 0;
};

using Value = std::variant<std::int64_t, bool>;

static std::int64_t integer(const Value& value) {
    if (const auto* result = std::get_if<std::int64_t>(&value)) {
        return *result;
    }
    throw std::runtime_error("expected integer");
}

static bool truthy(const Value& value) {
    if (const auto* result = std::get_if<bool>(&value)) {
        return *result;
    }
    return integer(value) != 0;
}

static std::string printValue(const Value& value) {
    if (const auto* number = std::get_if<std::int64_t>(&value)) {
        return std::to_string(*number);
    }
    return std::get<bool>(value) ? "true" : "false";
}

class Parser {
public:
    explicit Parser(std::vector<Token> tokens) : tokens_(std::move(tokens)) {}

    Value run() {
        if (match("fn")) {
            expect("main");
            expect("(");
            expect(")");
            Value result = block();
            expectEnd();
            return result;
        }
        Value result = block();
        expectEnd();
        return result;
    }

private:
    using Environment = std::unordered_map<std::string, Value>;

    Value block() {
        expect("{");
        Environment local = environment_;
        Value result = std::int64_t{0};
        while (!match("}")) {
            if (match("let")) {
                match("mut");
                std::string name = expectIdentifier();
                expect("=");
                Value value = expression();
                expect(";");
                local[name] = value;
                environment_ = local;
            } else {
                result = expression();
                if (!match("}")) {
                    expect(";");
                } else {
                    return result;
                }
            }
        }
        environment_ = std::move(local);
        return result;
    }

    Value expression() { return comparison(); }

    Value comparison() {
        Value left = addition();
        while (peek("==") || peek("!=") || peek("<") || peek(">") || peek("<=") || peek(">=")) {
            std::string op = take().text;
            Value right = addition();
            std::int64_t a = integer(left);
            std::int64_t b = integer(right);
            bool result = false;
            if (op == "==") result = a == b;
            if (op == "!=") result = a != b;
            if (op == "<") result = a < b;
            if (op == ">") result = a > b;
            if (op == "<=") result = a <= b;
            if (op == ">=") result = a >= b;
            left = result;
        }
        return left;
    }

    Value addition() {
        Value left = multiplication();
        while (peek("+") || peek("-")) {
            std::string op = take().text;
            std::int64_t a = integer(left);
            std::int64_t b = integer(multiplication());
            left = op == "+" ? Value(a + b) : Value(a - b);
        }
        return left;
    }

    Value multiplication() {
        Value left = unary();
        while (peek("*") || peek("/")) {
            std::string op = take().text;
            std::int64_t a = integer(left);
            std::int64_t b = integer(unary());
            if (op == "/" && b == 0) throw std::runtime_error("division by zero");
            left = op == "*" ? Value(a * b) : Value(a / b);
        }
        return left;
    }

    Value unary() {
        if (match("-")) {
            return Value(-integer(unary()));
        }
        if (match("if")) {
            Value condition = expression();
            Value thenValue = block();
            expect("else");
            Value elseValue = block();
            return truthy(condition) ? thenValue : elseValue;
        }
        return primary();
    }

    Value primary() {
        if (match("(")) {
            Value result = expression();
            expect(")");
            return result;
        }
        Token token = take();
        if (token.kind == Token::Kind::Integer) return token.integer;
        if (token.kind == Token::Kind::Identifier && token.text == "true") return true;
        if (token.kind == Token::Kind::Identifier && token.text == "false") return false;
        if (token.kind == Token::Kind::Identifier) {
            auto found = environment_.find(token.text);
            if (found == environment_.end()) throw std::runtime_error("unknown variable: " + token.text);
            return found->second;
        }
        throw std::runtime_error("expected expression, got: " + token.text);
    }

    bool peek(const std::string& text) const {
        return current().text == text;
    }

    bool match(const std::string& text) {
        if (!peek(text)) return false;
        ++position_;
        return true;
    }

    void expect(const std::string& text) {
        if (!match(text)) throw std::runtime_error("expected '" + text + "', got '" + current().text + "'");
    }

    std::string expectIdentifier() {
        Token token = take();
        if (token.kind != Token::Kind::Identifier) throw std::runtime_error("expected identifier");
        return token.text;
    }

    Token take() {
        if (current().kind == Token::Kind::End) throw std::runtime_error("unexpected end of input");
        return tokens_[position_++];
    }

    const Token& current() const { return tokens_[position_]; }

    void expectEnd() const {
        if (current().kind != Token::Kind::End) throw std::runtime_error("unexpected token: " + current().text);
    }

    std::vector<Token> tokens_;
    std::size_t position_ = 0;
    Environment environment_;
};

} // namespace rust_subset

int main(int argc, char** argv) {
    try {
        std::ostringstream input;
        if (argc == 2) {
            std::ifstream file(argv[1]);
            if (!file) throw std::runtime_error("cannot open " + std::string(argv[1]));
            input << file.rdbuf();
        } else {
            input << std::cin.rdbuf();
        }
        rust_subset::Parser parser(rust_subset::Lexer(input.str()).run());
        std::cout << rust_subset::printValue(parser.run()) << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "rust-subset: " << error.what() << '\n';
        return 1;
    }
}
