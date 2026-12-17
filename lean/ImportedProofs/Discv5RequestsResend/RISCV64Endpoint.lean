import ImportedProofs.Discv5RequestsResend.RISCV64Compare
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


variable {k : Fin 32}

theorem endpoint_args (base : Address) (h : Holding l j s) (k : Fin 32) :
    Comparing l j k 72 (endpointCall s base (record l j.val).base (record l k.val).base) := by
  refine ⟨h.arch,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try simp only [Requirements.ByteEqual.RISCV64.count,Model.ByteEqual.RISCV64.remaining,Model.ByteEqual.RISCV64.left,Model.ByteEqual.RISCV64.right,
      Model.ByteEqual.RISCV64.link,Model.ByteEqual.RISCV64.pc,endpointCall,called,advanceData]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    first | exact h.sp | rw [read_put]; rfl

theorem endpoint_entry (g : Space l i code) (h : Holding l j s)
    (b : CompareMapping p (endpointCall s base (record l j.val).base (record l k.val).base) code) :
    Requirements.ByteEqual.RISCV64.Entry (view p (endpointCall s base (record l j.val).base (record l k.val).base)) (endpointCall s base (record l j.val).base (record l k.val).base) ∧
    Comparing l j k 72 (endpointCall s base (record l j.val).base (record l k.val).base) :=
  let a := endpoint_args base h k
  ⟨a.enter g b,a⟩

theorem endpoint_frame (p : Placement) (base : Address) (k : Fin 32) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (endpointCall s base (record l j.val).base (record l k.val).base)) :=
  fun _ _ _ => rfl

theorem endpoint_return {xs} (en : Requirements.ByteEqual.RISCV64.Entry (view p (endpointCall s base (record l j.val).base (record l k.val).base)) (endpointCall s base (record l j.val).base (record l k.val).base))
    (run : Requirements.ByteEqual.RISCV64.Completed (endpointCall s base (record l j.val).base (record l k.val).base) t xs) :
    Resumed s t (sitePC base 34) ∧ t.mem = s.mem := by
  have abi := RISCV64.discv5_equal.equal.abi (view p (endpointCall s base (record l j.val).base (record l k.val).base)) (endpointCall s base (record l j.val).base (record l k.val).base) t xs en run
  have ra : (endpointCall s base (record l j.val).base (record l k.val).base).regs.get? .x1 = some (sitePC base 34) := by
    unfold endpointCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : Model.ByteEqual.RISCV64.link (endpointCall s base (record l j.val).base (record l k.val).base) = (sitePC base 34) := by rw [Model.ByteEqual.RISCV64.link,ra]; rfl
  have reg := abi.2.registers
  refine ⟨?_,abi.2.memory⟩
  refine ⟨abi.1.trans (congrArg some linkAt),(reg .x2 (by decide)).trans ?_,?_,
    Prod.ext ((reg .x3 (by decide)).trans ?_) ((reg .x4 (by decide)).trans ?_),
    ⟨_,(reg .x1 (by decide)).trans ra⟩⟩
  · unfold endpointCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro k lo hi
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine (reg .x8 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x9 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x18 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x19 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x20 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x21 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x22 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x23 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x24 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x25 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x26 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x27 (by decide)).trans ?_
      unfold endpointCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
  all_goals
    unfold endpointCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rfl

theorem endpoint_test {xs} (g : Space l i code) (h : Holding l j s)
    (d : Comparing l j k 72 (endpointCall s base (record l j.val).base (record l k.val).base))
    (en : Requirements.ByteEqual.RISCV64.Entry (view p (endpointCall s base (record l j.val).base (record l k.val).base)) (endpointCall s base (record l j.val).base (record l k.val).base))
    (run : Requirements.ByteEqual.RISCV64.Completed (endpointCall s base (record l j.val).base (record l k.val).base) t xs) :
    Resumed s t (sitePC base 34) ∧ Holding l j t ∧ Reply.CallFrame l code (ramView p s) (ramView p t) ∧
    t.regs.get? .x10 = some (pair (ramView p s) l j k 72) := by
  obtain ⟨back,mem⟩ := endpoint_return en run
  have push := endpoint_frame p base k g h
  have value := d.value en run
  rw [pair_fixed g push j k d.fit] at value
  refine ⟨back,back.holds h,?_,value⟩
  intro x _ _
  change (t.mem[(p.physical x).toNat]?).getD 0 = (s.mem[(p.physical x).toNat]?).getD 0
  rw [mem]

end Discv5.RequestsResend.RISCV64
