import ImportedProofs.Secp256k1Sign.DatagramEmptyLoaderX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

open Discv5.RecordBuild.Change (covers)
open Crypto.Poly1305.X86_64 (localAccesses DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

def scope : Crypto.Baseline.BorrowScope :=
  ⟨fun q => 1048576 ≤ q.toNat ∧ q.toNat < 0x400000,fun q => q.toNat < 1048576⟩

def authority : Authority := ⟨scope.protected,scope.exclusive,scope.shared⟩

theorem grant {base : Address} {n : Nat} (h : base.toNat + n ≤ 1048576) :
    covers scope.exclusive base n := by
  intro j hj
  change (base + BitVec.ofNat 64 j).toNat < 1048576
  have small : (BitVec.ofNat 64 j).toNat ≤ j := Nat.mod_le _ _
  rw [BitVec.toNat_add_of_lt (by omega)]
  omega

theorem high (j : Nat) (hj : j < 223) :
    (cpu.rip + BitVec.ofNat 64 j).toNat = 0x234390+j :=
  index (b := 0x234390) (j := j) (by omega)

theorem rights : FrameRights scope cpu buffers := by
  refine ⟨?_,grant (by decide +kernel),grant (by decide +kernel),
    fun j hj => .inr (grant (base := cpu.regs.rsp) (n := 8) (by decide +kernel) j hj),
    grant (by decide +kernel),
    fun j hj => .inr (grant (base := buffers.event) (n := 56) (by decide +kernel) j hj)⟩
  intro j hj
  left
  change 1048576 ≤ (cpu.rip + BitVec.ofNat 64 j).toNat ∧ (cpu.rip + BitVec.ofNat 64 j).toNat < 0x400000
  rw [high j hj]
  change j < 223 at hj
  omega

theorem canonical_scope (q : Address) (h : scope.protected q) : canonical q = true := by
  apply canonical_low
  rcases h with h|h
  · exact lt_trans h.2 (by decide)
  · exact lt_trans h (by decide)

theorem present {b : Block} (h : b.edge = none) (s : Cpu) :
    ∀ i ∈ block .linuxNode b, (localAccesses s i).isSome = true := by
  cases b <;> simp only [Block.edge,reduceCtorEq] at h
  all_goals
    simp only [block,List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq]
    repeat' constructor

theorem data {b : Block} {s : Cpu} {xs : List Instr} (h : b.edge = none)
    (sub : ∀ i ∈ xs, i ∈ block .linuxNode b)
    (ok : contained cpu buffers (parentTrace xs s)) : DataGrants authority xs s := by
  induction xs generalizing s with
  | nil => exact trivial
  | cons i xs ih =>
    have inside := sub i (by simp)
    obtain ⟨access,seen⟩ := Option.isSome_iff_exists.mp (present h s i inside)
    rw [parentTrace,operands_match h s i inside,seen] at ok
    rw [DataGrants]
    refine ⟨⟨access,seen,?_⟩,ih (fun _ mem => sub _ (List.mem_cons_of_mem _ mem))
      (fun e mem => ok e (List.mem_cons_of_mem _ mem))⟩
    rintro a ha _ ⟨k,hk,rfl⟩
    have bound : inRange cpu buffers a := (ok _ List.mem_cons_self).2 a ha
    obtain ⟨seen,write⟩ := rights.byte bound k hk
    refine ⟨canonical_scope _ seen,?_⟩
    split
    · exact write ‹_›
    · exact seen

theorem allowed {b : Block} {s : Cpu} {sp : Word} (h : b.edge = none)
    (atPC : AtSite cpu.rip sp b s) (fields : Addresses cpu buffers s b) :
    DataGrants authority (block .linuxNode b) s :=
  data h (fun _ k => k) (atPC.inside .linuxNode fields)

end Discv5.OnDatagram.X86_64.Example
