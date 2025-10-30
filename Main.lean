import Musings

def main : IO Unit :=
  IO.println $ s!"Hello,     {hello}!".collapseSpaces
