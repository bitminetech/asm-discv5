import ImportedProofs.Secp256k1Sign.StepSeedRunRISCV64
import ImportedProofs.Secp256k1Sign.InitSeedEntryRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}


def reseedImage : LinkLayout → LinkedImage
  | .linuxNode => .node
  | .linuxRunner => .runner

theorem seed_loan {layout ordinary p m}
    (view : VirtualState layout m (seedEntry l base t))
    (a : InitReseedEntry layout p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) m)
    (peers : ReseedPeerEntry layout ordinary p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) m)
    (footprint : Init.RISCV64.SeedFootprint layout (seedEntry l base t)) :
    Reseeding.Entry layout ordinary p (reseedImage l) (base + relative l .reseed) (seedEntry l base t) m := by
  have pc : (seedEntry l base t).pc = base + relative l .reseed := rfl
  exact ⟨⟨{a.geometry with pc := pc},a.decode,view,a.copy,a.shaLoaded,a.shaPrefixProtected,
    a.shaCopyProtected,a.shaEven,a.returnEven,a.sha,a.restore⟩,peers,footprint⟩

end Discv5.Step.RISCV64
