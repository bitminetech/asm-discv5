import ImportedProofs.Discv5SendWhoareyouX86_64.Scope

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

inductive Location (original : Cpu) : Fragment → Cpu → Prop
  | header : Location original .header original
  | mask {s : Cpu} : Location original .mask s
  | iv {s : Cpu} (ctx : s.regs.r15 = original.regs.rdi) : Location original .iv s
  | masked {s : Cpu} : Location original .masked s
  | send {s : Cpu} : Location original .send s
  | leave {s : Cpu} (sp : s.regs.rsp = original.regs.rsp - 56#64) : Location original .leave s

theorem Location.data_borrowed {original s : Cpu} {fragment : Fragment}
    {base copy ctr send : Val} {capacity : Nat} (location : Location original fragment s)
    (live : s.ms = none) (stack : StackLoan original) (scratch : (scratchRegion original).Valid) :
    let scope := borrow original base copy ctr send capacity
    (∀ a ∈ operandTrace fragment.instructions s, a.write = false → ∀ p, DataByte a p → scope.protected p) ∧
    (∀ a ∈ operandTrace fragment.instructions s, a.write = true → ∀ p, DataByte a p → scope.exclusive p) := by
  cases location with
  | header =>
    refine ⟨?_, ?_⟩
    · intro a present load
      have write := (header_accesses live stack scratch a present).1
      rw [write] at load
      contradiction
    · intro a present _ p byte
      rcases (header_accesses live stack scratch a present).2 p byte with inStack | inScratch
      · exact .inl inStack
      · exact .inr (.inl inScratch)
  | mask =>
    rw [mask_operands]
    simp
  | iv ctx =>
    refine ⟨?_, ?_⟩
    · intro a present load
      have write := (iv_accesses live ctx scratch a present).1
      rw [write] at load
      contradiction
    · intro a present _ p byte
      exact .inr (.inl ((iv_accesses live ctx scratch a present).2 p byte))
  | masked =>
    rw [masked_operands]
    simp
  | send =>
    rw [send_operands]
    simp
  | leave sp =>
    refine ⟨?_, ?_⟩
    · intro a present _ p byte
      rcases (leave_accesses live sp stack a present).2 p byte with inStack | inReturn
      · exact .inr (.inl inStack)
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr inReturn))))))
    · intro a present store
      have read := (leave_accesses live sp stack a present).1
      rw [read] at store
      contradiction

theorem fragment_schedule {original s : Cpu} {fragment : Fragment}
    {base copy ctr send : Val} {capacity : Nat} {edges : CallWords}
    (location : Location original fragment s)
    (pc : s.rip = base + BitVec.ofNat 64 fragment.sites.head!) (live : s.ms = none)
    (stack : StackLoan original) (scratch : (scratchRegion original).Valid)
    (code : (⟨base, extent⟩ : Region).Valid)
    (relocations : Relocations base copy ctr send edges) (resident : ExactLoaded base edges s.mem)
    (codeImmutable : ∀ i < extent, ¬(borrow original base copy ctr send capacity).exclusive (base + BitVec.ofNat 64 i))
    (env : Environment (borrow original base copy ctr send capacity)) (tick : Nat) :
    let observations := scalarEvents fragment.instructions s
    let out := fragment.run s
    Retires base edges s observations out ∧
      ExactLoaded base edges out.mem ∧
      (∀ p, ¬(borrow original base copy ctr send capacity).exclusive p → out.mem.read p = s.mem.read p) ∧
      ∀ mem, KeepsBorrowed (borrow original base copy ctr send capacity) s.mem.read mem.read →
        ∃ finalMem, Scheduled base edges env tick {s with mem := mem} observations {out with mem := finalMem} ∧
          KeepsBorrowed (borrow original base copy ctr send capacity) out.mem.read finalMem.read := by
  dsimp only
  obtain ⟨read, write⟩ := location.data_borrowed (base := base) (copy := copy) (ctr := ctr) (send := send)
    (capacity := capacity) live stack scratch
  have access := fragment.access (edges := edges) pc live (caller_code code) read write
  obtain ⟨serial, image, frame⟩ := fragment.retire pc live relocations resident codeImmutable access
  exact ⟨serial, image, frame, fun m kept => serial.stable env access tick m kept⟩

theorem call_schedule {original s : Cpu} {call : Callee} {base copy ctr send : Val} {edges : CallWords}
    {capacity : Nat} (entry : CallEntry call base copy ctr send edges s)
    (position : s.regs.rsp = original.regs.rsp - 56#64)
    (stack : StackLoan original) (code : (⟨base, extent⟩ : Region).Valid)
    (env : Environment (borrow original base copy ctr send capacity)) :
    ∀ tick m, KeepsBorrowed (borrow original base copy ctr send capacity) s.mem.read m.read →
      ∃ finalMem, Scheduled base edges env tick {s with mem := m} [CallEvent call base copy ctr send s]
        {called s (call.destination copy ctr send) with mem := finalMem} ∧
        KeepsBorrowed (borrow original base copy ctr send capacity)
          (called s (call.destination copy ctr send)).mem.read finalMem.read := by
  intro tick m same
  have all e (member : e ∈ [CallEvent call base copy ctr send s]) :
      CallAccess (borrow original base copy ctr send capacity) (ReportedAccess e.1 e.2.1 e.2.2) := by
    obtain rfl := List.mem_singleton.mp member
    exact call_access entry position stack code
  exact entry.retire.stable env all tick m same

end Discv5.SendWhoareyou.X86_64
