import ImportedProofs.Secp256k1Sign.InitBadRightsX86_64
import ImportedProofs.Secp256k1Sign.InitBadConstantsX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

open Crypto.Secp256k1.PublicKey.X86_64 (constants)

structure Mounted (s : Cpu) : Prop where
  pc : s.rip = keyBase
  live : s.ms = none
  stack : s.regs.get .rsp = 917496
  src : s.regs.get .rdi = 131072
  dst : s.regs.get .rsi = 917600
  back : s.mem.readSize .q (s.regs.get .rsp) = 2097205
  cells : ∀ q : Address, 2121728 ≤ q.toNat → q.toNat < 2131480 →
    s.mem.read q = contents q.toNat

variable {s : Cpu}

private theorem delta_bound {n : Nat} (h : n < 2131480) : n - 2091072 < 40408 := by omega

theorem mounted {g : ZeroLoan plan .stage (startCPU cpu)} {u tr}
    (run : ZeroRun g 2096 u tr) :
    Mounted (invoke plan.link args .publicKey (atKey u)) := by
  have site : KeySite args (atKey u) :=
    launch.stage.cleared (g.entry launch.stage.sitePC) run
  refine ⟨rfl,site.sitePC.live,congrArg (· - 8#64) site.sitePC.stack,
    site.src,site.dst,pushed plan.link .publicKey args _,?_⟩
  have off := outside_stage (b := 2121728) (n := 9752) (by decide) (by decide)
  intro q lo hi
  have i : q.toNat - 2121728 < 9752 := by omega
  have eq : q = 2121728#64 + BitVec.ofNat 64 (q.toNat - 2121728) := by
    apply BitVec.eq_of_toNat_eq
    rw [location (by omega)]
    omega
  have keep := (site.sitePC.push_keeps (l := plan.link) off.link _ i).trans
    (launch.stage.outside run off _ i)
  unfold window at keep
  rw [← eq] at keep
  rw [keep,launch.outside _ (outside_save (.inr (by omega)))]
  change ram.read q = _
  apply stored
  left
  unfold locations
  apply List.mem_append_right
  have addr : q = 2091072#64 + BitVec.ofNat 64 (q.toNat - 2091072) := by
    apply BitVec.eq_of_toNat_eq
    rw [location (by omega)]
    omega
  rw [addr]
  exact inside (delta_bound hi)

theorem Mounted.constant (m : Mounted s) (q : Address) (hit : (constants keyBase).Contains q) :
    s.mem.read q = literal (q.toNat - 2131112) := by
  change 2131112 ≤ q.toNat ∧ q.toNat < 2131480 at hit
  rw [m.cells _ (by omega) hit.2,contents,if_pos hit.1]

theorem Mounted.loaded (m : Mounted s) (r : Routine) :
    Crypto.X86_64.FieldReplay.loaded ((family keyBase).bytes r) ((family keyBase).address r) s := by
  obtain ⟨lo,hi,val⟩ := present r
  intro i h
  have same : ((family keyBase).address r + BitVec.ofNat 64 i).toNat =
      ((family keyBase).address r).toNat + i := by
    rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega),BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [m.cells _ (by omega) (by omega),same,val i h]

end Discv5.Init.X86_64.Example
