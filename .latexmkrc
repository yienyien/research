# Shared latexmk configuration for every document (thesis/, papers/*/).
# Run through scripts/build.sh, which passes this file with -r and -cd.
use Cwd qw(abs_path);
use File::Basename qw(dirname);

my $root = dirname(abs_path(__FILE__));

$pdf_mode = 4;            # LuaLaTeX
$bibtex_use = 2;          # biber, run when needed
$out_dir = 'build';
$lualatex = 'lualatex -interaction=nonstopmode -halt-on-error -file-line-error %O %S';

# Shared notation (common/*.sty) and bibliography (common/*.bib) for all documents.
$ENV{TEXINPUTS} = "$root/common//:" . ($ENV{TEXINPUTS} // '');
$ENV{BIBINPUTS} = "$root/common//:" . ($ENV{BIBINPUTS} // '');
