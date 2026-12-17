import ImportedProofs.Discv5RequestDispatch.RISCV64Store

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

structure Linear (p : Placement) (l : Layout) (code : Address → Prop) : Prop where
  unique : Reply.RISCV64.Unique p l code
  contiguous : ∀ (a : Address) (n : Nat), SendMessage.Within (⟨a,n⟩ : Crypto.Baseline.Region) l.stateArea →
    n ∈ [1,2,4,8] → a.toNat % n = 0 →
    ∀ k < n, p.physical (a+BitVec.ofNat 64 k) = p.physical a + BitVec.ofNat 64 k
  aligned : l.state.toNat % 8 = 0

variable {code : Address → Prop}

theorem Linear.mapped (m : Linear p l code) (g : Space l i code)
    {a : Address} {n : Nat} (sub : SendMessage.Within (⟨a,n⟩ : Crypto.Baseline.Region) l.stateArea)
    (size : n ∈ [1,2,4,8]) (aligned : a.toNat % n = 0) : Mapped p l code a n :=
  ⟨m.unique,fun _ hk => (g.data (.inl (sub.2 _ (mem_byte sub.1 hk)))).1,
    m.contiguous a n sub size aligned⟩

theorem Linear.counter (m : Linear p l code) (g : Space l i code) :
    Mapped p l code (l.state+176) 8 := by
  apply m.mapped g (counter_inside g.valid) (by decide)
  have eq : (l.state+176).toNat = l.state.toNat+176 :=
    SendMessage.offset_nat g.valid.state.1 (off := 176) (n := 8) (by change 176+8 ≤ 245392; decide) (by decide)
  change (l.state+176).toNat % 8 = 0
  rw [eq]
  have := m.aligned
  omega

theorem Linear.slot (m : Linear p l code) (g : Space l i code) (j : Fin 32) (off n : Nat)
    (fit : off+n ≤ 152) (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (even : off % n = 0) :
    Mapped p l code ((record l j.val).base + BitVec.ofNat 64 off) n := by
  have r := record_inside g.valid j.isLt
  have pos : 0 < n := by omega
  apply m.mapped g ((SendMessage.offset_within r.1 (off := off) (n := n) fit pos).trans r)
  · simpa using size
  · have addr : (record l j.val).base.toNat = l.state.toNat + (233136 + 152*j.val) :=
      SendMessage.offset_nat g.valid.state.1 (off := 233136+152*j.val) (n := 152)
        (by change 233136+152*j.val+152 ≤ 245392; omega) (by decide)
    have eq : ((record l j.val).base+BitVec.ofNat 64 off).toNat = (record l j.val).base.toNat+off :=
      SendMessage.offset_nat r.1 fit pos
    rw [eq,addr]
    have := m.aligned
    rcases size with rfl|rfl|rfl|rfl <;> omega

end Discv5.RequestDispatch.RISCV64
