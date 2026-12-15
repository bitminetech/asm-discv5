import ImportedProofs.Discv5ENRDecode.RISCV64.PointRun
import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyRun
import Proofs.Discv5IDVerifyRISCV64FirstReturn

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length user_trace_first_return)
variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {u v s : CPU} {groups : List (List Access)} {peers : List (Option (PeerWrite layout ram))}

private theorem peer_prefix {α : Type} (xs : List (Option α)) {n : Nat} (eq : xs.length = n) :
    xs = peerWindow (fun i => xs[i]?.join) 0 n := by
  subst n
  apply List.ext_getElem
  · rw [peerWindow_length]
  · intro i hi _
    simp [peerWindow, List.getElem?_eq_getElem hi]

theorem Point.Path.rejoin (path : Point.Path u groups v)
    (platform : PeerPlatform layout ram start s) (here : Live layout ram start s m u)
    (covered : ∀ a, (Discv5.Imported.Secp256k1Decompress.RISCV64.scope u).protected a → layout.observed a)
    (time : peers.length = groups.length)
    (actual : Point.Native layout ram m peers (u.reg 1) groups out)
    (resumed : Live layout ram start s out v)
    {other : List (List Access)} {w : CPU} (alt : Point.Path u other w) :
    other.length = groups.length ∧ Point.Native layout ram m peers (u.reg 1) other out := by
  let env := fun i : Nat => peers[i]?.join
  obtain ⟨final, changed, live⟩ := alt.schedule platform here covered
    (peerWindow_length env 0 other.length)
  obtain ⟨_, ran⟩ := actual.trace
  obtain ⟨_, switched⟩ := changed.trace
  have a := user_trace_first_return ran (peer_prefix _ time)
    (resumed.view.regs.pc.trans (congrArg some path.returned)) actual.first
  have b := user_trace_first_return switched rfl
    (live.view.regs.pc.trans (congrArg some alt.returned)) changed.first
  obtain ⟨len, eq⟩ := b.deterministic a
  subst final
  rw [len, show peerWindow env 0 groups.length = peers from (peer_prefix peers time).symm] at changed
  exact ⟨len, changed⟩


theorem Verifier.Path.rejoin (path : Verifier.Path u groups v)
    (platform : PeerPlatform layout ram start s) (here : Live layout ram start s m u)
    (covered : ∀ a, (Discv5.Imported.Secp256k1Verify.RISCV64.scope u).protected a → layout.observed a)
    (time : peers.length = groups.length)
    (actual : Verifier.Native layout ram m peers (u.reg 1) groups out)
    (resumed : Live layout ram start s out v)
    {other : List (List Access)} {w : CPU} (alt : Verifier.Path u other w) :
    other.length = groups.length ∧ Verifier.Native layout ram m peers (u.reg 1) other out := by
  let env := fun i : Nat => peers[i]?.join
  obtain ⟨final, changed, live⟩ := alt.schedule platform here covered
    (peerWindow_length env 0 other.length)
  obtain ⟨_, ran⟩ := actual.trace
  obtain ⟨_, switched⟩ := changed.trace
  have a := user_trace_first_return ran (peer_prefix _ time)
    (resumed.view.regs.pc.trans (congrArg some path.returned)) actual.first
  have b := user_trace_first_return switched rfl
    (live.view.regs.pc.trans (congrArg some alt.returned)) changed.first
  obtain ⟨len, eq⟩ := b.deterministic a
  subst final
  rw [len, show peerWindow env 0 groups.length = peers from (peer_prefix peers time).symm] at changed
  exact ⟨len, changed⟩

end Discv5.ENRDecode.RISCV64
