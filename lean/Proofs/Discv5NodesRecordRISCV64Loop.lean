import Proofs.Discv5NodesRecordRISCV64Expand

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def loopTrace (base : Address) : Nat → List Access
  | 0 => []
  | i+1 => roundTrace base ++ loopTrace base i

theorem loopTrace_length (base : Address) (i : Nat) : (loopTrace base i).length = 3 * i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [loopTrace,List.length_append,ih]
    change 3 + _ = _
    omega

structure Counted (s t : Machine) (base out : Address) : Prop where
  live : Kept s t
  mem : t.mem = s.mem
  pc : t.regs.get? .PC = some (sitePC base 29)
  counter : t.regs.get? .x21 = some out
  rest : ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x21 →
    t.regs.get? r = s.regs.get? r

theorem round_registers (s : Machine) (base a k : Address) :
    let t := roundState s base a k
    t.regs.get? .PC = some (sitePC base (roundTarget a)) ∧
    t.regs.get? .x5 = some (a >>> 8) ∧ t.regs.get? .x21 = some (k+1) ∧
    ∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x21 →
      t.regs.get? r = s.regs.get? r := by
  intro t
  refine ⟨read_put _ _ _,?_,?_,?_⟩
  · unfold t roundState branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  · unfold t roundState branchState advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  · intro r pc next a5 a21
    unfold t roundState branchState advanceData
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ a5,read_put_other _ _ _ _ a21]

theorem Count.run {p : Placement} {s : Machine} {base stop a k out : Address} {i : Nat}
    (counted : Count a k i out)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 26))
    (src : s.regs.get? .x5 = some a) (ctr : s.regs.get? .x21 = some k) :
    ∃ t, BodyReplay base stop s (loopTrace base i) t ∧ Counted s t base out := by
  induction counted generalizing s with
  | @last n k last =>
    obtain ⟨path,live⟩ := round_run region pc src ctr
    obtain ⟨atPc,_,value,others⟩ := round_registers s base n k
    rw [roundTarget,if_neg (fun ne => ne last)] at atPc
    exact ⟨_,path,live,rfl,atPc,value,others⟩
  | @more n k out i more _ ih =>
    let u := roundState s base n k
    obtain ⟨path,live⟩ := round_run region pc src ctr
    obtain ⟨atPc,source,value,others⟩ := round_registers s base n k
    rw [roundTarget,if_pos more] at atPc
    have ready (t : Machine) (h : Kept u t) (m : t.mem = u.mem) : Ready p t base stop :=
      region t (live.trans h) m
    obtain ⟨t,tail,done⟩ := ih ready atPc source value
    refine ⟨t,path.append tail,live.trans done.live,done.mem,done.pc,done.counter,?_⟩
    intro r h1 h2 h3 h4
    exact (done.rest r h1 h2 h3 h4).trans (others r h1 h2 h3 h4)

def longTrace (base n : Address) := mark base 25 :: loopTrace base (RLPHeader.lengthBytes n)

theorem expand_run {p : Placement} {s : Machine} {base stop n : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25))
    (src : s.regs.get? .x7 = some n) (ctr : s.regs.get? .x21 = some 1#64)
    (long : 55 < n.toNat) :
    ∃ t, BodyReplay base stop s (longTrace base n) t ∧
      Counted s t base (BitVec.ofNat 64 (prefixWidth n)) ∧ (longTrace base n).length ≤ 25 := by
  let u := advanceData s (sitePC base 26) .x5 n
  have moved : BodyReplay base stop s [mark base 25] u := by
    have run := move_register (region s (.refl s) rfl) 25 pc (.Regidx 7) (.Regidx 5) n rfl src
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept (.refl s) _ _ _ rfl
  have ready (t : Machine) (h : Kept u t) (m : t.mem = u.mem) : Ready p t base stop :=
    region t (ku.trans h) m
  have arg : u.regs.get? .x5 = some n :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have other (r : Register) (h1 : r ≠ .PC) (h2 : r ≠ .nextPC) (h3 : r ≠ .x5) :
      u.regs.get? r = s.regs.get? r := by
    unfold u advanceData
    rw [read_put_other _ _ _ _ h1,read_put_other _ _ _ _ h3,read_put_other _ _ _ _ h2]
  have initial := (other .x21 (by decide) (by decide) (by decide)).trans ctr
  obtain ⟨counted,bound⟩ := width n long
  obtain ⟨t,tail,done⟩ := counted.run ready (read_put _ _ _) arg initial
  refine ⟨t,moved.append tail,⟨ku.trans done.live,done.mem,done.pc,done.counter,?_⟩,?_⟩
  · intro r h1 h2 h3 h4
    exact (done.rest r h1 h2 h3 h4).trans (other r h1 h2 h3)
  · rw [longTrace,List.length_cons,loopTrace_length]
    omega

end Discv5.NodesRecord.RISCV64
