import ImportedProofs.Discv5SendMessage.X86_64QueueArea

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Discv5.SendPacket.X86_64

variable {base : Address} {prior : Cpu}

structure QueueHost (l : Layout) (code : Address → Prop) (grants : SendPacket.X86_64.Grants) (s : Cpu) : Prop where
  image : SendPacket.X86_64.ImageLoaded s.rip s.mem
  actionImage : Discv5.Action.X86_64.ImageLoaded (actionPC s.rip) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (zeroPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 6592 ≤ s.rip.toNat
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (SendPacket.X86_64.continuation s) = true
  returnExec : grants.executable (SendPacket.X86_64.continuation s)
  codeGrant : ∀ r ∈ imageRegions s, ∀ a, r.Contains a → grants.executable a ∧ canonical a = true
  text : ∀ r ∈ imageRegions s, ∀ q, r.Contains q → code q
  resume : code (SendPacket.X86_64.continuation s)
  returnOutside : ∀ r ∈ imageRegions s, ¬r.Contains (SendPacket.X86_64.continuation s)
  read : ∀ q, privateArea l q → grants.readable q ∧ canonical q = true
  write : ∀ q, l.stack.Contains q ∨ l.actions.Contains q → grants.writable q

theorem queue_apart {g} (v : l.Valid i) (a : l.isa = .x86_64) (sep : CodeSeparate l code)
    (ptr : s.regs.rsp = l.childSP)
    (shape : QueueShape s l) (host : QueueHost l code g s) :
    (∀ r ∈ Action.X86_64.loan s :: readRegions s,
      r.Disjoint (SendPacket.X86_64.stack s) ∧ r.Disjoint (actionStack s)) ∧
    (∀ r ∈ readRegions s, r.Disjoint (Action.X86_64.loan s)) := by
  have sub := queue_stack v a ptr
  have stack (q) (h : LocalWrite s q) := (Layout.frame_stack v).2 q (sub q h).1
  have act (q) (h : (Action.X86_64.loan s).Contains q) : l.actions.Contains q := by
    rw [shape.buffer] at h
    exact h
  have safe (r : Region) (member : r ∈ readRegions s) (q : Address) (h : r.Contains q) :
      ¬ LocalWrite s q ∧ ¬ l.actions.Contains q := by
    have data (u : inputByte l q) : ¬ LocalWrite s q ∧ ¬l.actions.Contains q :=
      ⟨fun w => u.stack v (stack q w),u.actions v⟩
    unfold readRegions at member
    simp only [List.mem_cons] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|image
    · exact data (shape.target q h)
    · exact data (shape.header q h)
    · exact data (shape.payload q h)
    · unfold returnSlot at h
      rw [ptr] at h
      have link := (return_area (s := s) v a ptr).1
      have keep : l.stack.Contains q := by
        apply link.2
        unfold Reseed.X86_64.originalReturn
        change (Crypto.Baseline.Region.mk s.regs.rsp 8).Contains q
        rw [ptr]
        exact h
      exact ⟨fun w => (sub q w).2 h,fun b => v.stackActions q ⟨keep,b⟩⟩
    · exact data (shape.slot q h)
    · have text := sep q (host.text r image q h)
      exact ⟨fun w => text (.inl (stack q w)),fun b => text (.inr (.inr (.inr b)))⟩
  constructor
  · intro r member
    have avoid (q) (h : r.Contains q) : ¬ LocalWrite s q := by
      rcases List.mem_cons.mp member with eq|inside
      · subst r
        exact fun w => v.stackActions q ⟨stack q w,act q h⟩
      · exact (safe _ inside q h).1
    exact ⟨fun q h w => avoid q h (.inl w),fun q h w => avoid q h (.inr w)⟩
  · exact fun r member q h w => (safe r member q h).2 (act q w)

end Discv5.SendMessage.X86_64
