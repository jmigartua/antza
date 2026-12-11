//! `antza` from the terminal: the command (`antza_cli::run`) with the arguments given, its exit code returned.
fn main() {
    let code = antza_cli::run(std::env::args().skip(1).collect());
    if code != 0 {
        std::process::exit(code);
    }
}
