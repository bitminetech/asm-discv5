import ImportedProofs.Secp256k1Sign.InitGateBuildRISCV64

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

theorem Gate.publish {r : CopyLoan p .publish s} {tr}
    (gate : Gate q xs ys s .publish r.m) (site : Committing f s a)
    (run : CopyRun r 2096 t tr) :
    Reached q (xs ++ [(.call .publish,s)]) (ys ++ [.copy tr]) t := by
  have text := site.outside run q.text.output
  have rights := run.permissions
  obtain ⟨m,done,proj,rfl⟩ := run
  have entry := r.entry site.sitePC
  obtain ⟨_,pos,last⟩ := done.after site.sitePC r.view entry
  rw [site.dst,site.len] at last
  rw [clearState,(At.clear_call pos last).2.1] at text
  exact gate.release (.copy r (.inr ⟨rfl,rfl⟩) entry done proj) proj.mapped rights text

theorem Gate.clear {r : ZeroLoan p .clear s} {tr}
    (gate : Gate q xs ys s .clear r.m) (site : Clearing f s a)
    (run : ZeroRun r 243296 t tr) :
    Reached q (xs ++ [(.call .clear,s)]) (ys ++ [.zero tr]) t := by
  have text := site.outside run q.text.output
  have rights := run.permissions
  rw [(successful (run.resume site.sitePC)).2] at text
  obtain ⟨_,done,proj,rfl⟩ := run
  exact gate.release (.zero r (.inr ⟨rfl,rfl⟩) (r.entry site.sitePC) done proj)
    proj.mapped rights text

theorem Gate.clearing {r : CopyLoan p .publish s} {tr}
    (gate : Gate q xs ys s .publish r.m) (env : Hardware q) (site : Committing f s a)
    (run : CopyRun r 2096 t tr) (next : Clearing f (clearState t) a) :
    ∃ loan : ZeroLoan p .clear (clearState t),
      Gate q ((xs ++ [(.call .publish,s)]) ++ [(.args .clear,t)]) (ys ++ [.copy tr])
        (clearState t) .clear loan.m := by
  have moved := gate.publish site run
  have args := moved.step env.toPlatform (.args .clear) (run.resume site.sitePC) rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform next.sitePC
  obtain ⟨loan,rfl⟩ := env.zero jump (.inr rfl)
  exact ⟨loan,jump⟩

end Discv5.Init.RISCV64
