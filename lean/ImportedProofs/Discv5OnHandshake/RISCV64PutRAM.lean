import ImportedProofs.Discv5OnHandshake.RISCV64PutLayout

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout)
open SessionPut.RISCV64
open SessionFind.RISCV64 (statePointer context)
open LogDistance.RISCV64 (Machine link)
open Bucket.RISCV64 (Placement view savedGpr)
open PacketEncode.RISCV64 (ramView view_word)
open OnMessagePacket (local_slice callSP)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Bucket.RISCV64 (OrdinaryWordWrite)
open StoreBE.RISCV64 (OrdinaryByteWrite)

def PutWrite (l : Layout) (a : Word) := l.stack.Contains a ∨ l.stateArea.Contains a
def PutRead (l : Layout) (a : Word) := l.scratch.Contains a ∨ PutWrite l a

structure PutRAM (p : Placement) (s : Machine) (l : Layout) (base : Word) : Prop where
  user : s.regs.get? .cur_privilege = some .User
  profile : ∀ t, Discv5.SessionFind.RISCV64.Kept s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  dataProfile : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → DataProfile t
  fetchRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (SessionPut.RISCV64.callerCode base) addr width ∨ Span (findCode base) addr width ∨
     Span (equalCode base) addr width ∨ Span (copyCode base) addr width) →
    ReadAt (view p t) t addr (p.physical addr) width (.InstructionFetch ())
  bytesRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, PutRead l addr →
    ReadAt (view p t) t addr (p.physical addr) 1 (.Load .Data)
  wordRAM : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, SpanOf (PutRead l) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view p t) t addr (p.physical addr) 8 (.Load .Data)
  writeByte : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, l.stateArea.Contains addr →
    OrdinaryByteWrite t addr (p.physical addr)
  writeWord : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, SpanOf (PutWrite l) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  address : ∀ t, Discv5.SessionFind.RISCV64.Stable p s t → ∀ addr, PutRead l addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  execGrant : ∀ addr, InputCode base addr → p.executable addr
  readGrant : ∀ addr, PutRead l addr → p.readable addr
  writeGrant : ∀ addr, PutWrite l addr → p.writable addr
  ordinary : ∀ addr, InputCode base addr ∨ PutRead l addr ∨ PutWrite l addr →
    p.ordinary (p.physical addr)
  contiguous : ∀ addr, SpanOf (PutWrite l) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  code : ∀ a b, InputCode base a → PutWrite l b → p.physical a ≠ p.physical b
  distinct : ∀ a b, PutRead l a ∨ l.actions.Contains a → PutWrite l b →
    p.physical a = p.physical b → a = b

theorem PutRAM.mapping (host : PutRAM p s l base) (v : l.Valid d) : PutMapping p l := by
  intro a b h w
  apply host.distinct a b _ w
  rcases h with (sc|ac|st)|saved
  · exact .inl (.inl sc)
  · exact .inr ac
  · exact .inl (.inr (.inr st))
  · exact .inl (.inr (.inl ((OnMessagePacket.saves_inside v).2 _ saved)))

theorem put_permissions (v : l.Valid d) (layout : PutLayout p s l)
    (args : PutArgs l s) (data : Cache l i (ramView p s)) :
    (∀ a, (outputSlot p s).Contains a → l.stateArea.Contains a) ∧
    (∀ a, Readable p s a → PutRead l a) ∧ (∀ a, Writable p s a → PutWrite l a) ∧
    (∀ a, ImmutableData p s a → ¬Writable p s a) := by
  have slot (a) (h : (outputSlot p s).Contains a) : l.stateArea.Contains a := by
    rw [outputSlot,put_selected args data] at h
    exact (chosen_inside v i).2 _ h
  have other (a) (h : ImmutableData p s a) :
      l.scratch.Contains a ∨ l.stateArea.Contains a ∧ ¬(outputSlot p s).Contains a := by
    have area := put_areas v
    rcases h with ctx|clk|id|ep|write|read|⟨tableAt,neq⟩
    · change (Baseline.Region.mk (scratch s + 8) 8).Contains a at ctx
      rw [layout.work] at ctx
      exact .inl (area.context.2 a ctx)
    · rw [clockLoan,clock,layout.work] at clk
      exact .inl (area.clock.2 a clk)
    · change (Baseline.Region.mk (needle s) 32).Contains a at id
      rw [layout.id] at id
      exact .inl (area.id.2 a id)
    · change (Baseline.Region.mk (endpoint s) 32).Contains a at ep
      rw [layout.ep] at ep
      exact .inl (area.endpoint.2 a ep)
    · rw [writeKeyLoan,layout.write] at write
      exact .inl (area.write.2 a write)
    · rw [readKeyLoan,layout.read] at read
      exact .inl (area.read.2 a read)
    · change (Baseline.Region.mk (table p s) (256*112)).Contains a at tableAt
      rw [layout.tab] at tableAt
      exact .inr ⟨area.table.2 a tableAt,neq⟩
  refine ⟨slot,?_,?_,?_⟩
  · rintro a (imm|tab|st)
    · exact (other a imm).imp_right fun x => .inr x.1
    · change (Baseline.Region.mk (table p s) (256*112)).Contains a at tab
      rw [layout.tab] at tab
      exact .inr (.inr ((put_areas v).table.2 a tab))
    · exact .inr (.inl (layout.stack_in v st))
  · rintro a (out|st)
    · exact .inr (slot a out)
    · exact .inl (layout.stack_in v st)
  · intro a imm
    rcases other a imm with sc|⟨state,neq⟩
    · exact fun h => h.elim (fun o => v.stateScratch a ⟨slot a o,sc⟩)
        (fun st => v.stackScratch a ⟨layout.stack_in v st,sc⟩)
    · exact fun h => h.elim neq (fun st => v.stackState a ⟨layout.stack_in v st,state⟩)

end Discv5.OnHandshake.RISCV64
