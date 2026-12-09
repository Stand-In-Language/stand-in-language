{
  description = "Telomare, from its laws";

  # Bend 2, pinned: the laws are checked with this one.
  inputs.bend.url = "github:bendlang/bend/0ba4e5ec0d3c9e93d653883b9184488468040001";

  outputs =
    { self, bend }:
    let
      system = "x86_64-linux";
    in
    {
      packages.${system} = {
        bend = bend.packages.${system}.default;
        default = self.packages.${system}.bend;
      };
      apps.${system}.default = bend.apps.${system}.default;
    };
}
