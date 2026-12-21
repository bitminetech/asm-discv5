import ImportedProofs.Secp256k1Sign.InitGateSeedRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

theorem Gate.signed {x tr} {sitePC : BuildSite f s a d}
    {r : SignLoan p sitePC x} (h : Gate q xs ys s .build r.grant.entered)
    (run : (sitePC.mount r.grant r.cpu r.input).Scheduled r.env r.tick v n tr) :
    Reached q (xs ++ [(.call .build,s)]) (ys ++ [.sign tr]) (afterBuild v) := by
  obtain ⟨_,_,_,_,seen,_⟩ := run.1
  have view := (seen.guarantees ((sitePC.mount r.grant r.cpu r.input).entry r.env)).2.1.1
  have same (i : Nat) (hi : i < size p) :
      (afterBuild v).mem.cells (f.base + BitVec.ofNat 64 i) =
        s.mem.cells (f.base + BitVec.ofNat 64 i) := by
    rw [size,image_extent] at hi
    have keep := run.2.2 i hi
    change (afterBuild v).mem.cells (r.grant.cpu.reg 1 -
      BitVec.ofNat 64 (site .build + 4) + BitVec.ofNat 64 i) = r.grant.cpu.mem.cells
        (r.grant.cpu.reg 1 - BitVec.ofNat 64 (site .build + 4) + BitVec.ofNat 64 i) at keep
    rw [r.cpu,h.sitePC.link,Frame.back,BitVec.add_sub_cancel,invoke_memory] at keep
    exact keep
  exact h.release (.sign r run) view (KeepsX.cells same)
    (fun i hi => Crypto.ARM64.Imported.read8_of_cell _ (same i hi))

end Discv5.Init.RISCV64
