import ImportedProofs.Discv5SendMessage.X86_64Persist

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

private theorem spills_free {initial : Cpu} (v : l.Valid i) (a : l.isa = .x86_64)
    (sep : CodeSeparate l code) (image : ∀ q, (callerCode initial).Contains q → code q)
    (live : Live s l) :
    (∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+BitVec.ofNat 64 j)) ∧
    (∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+8+BitVec.ofNat 64 j)) := by
  have sub := (spills_inside v a).1
  have away (off : Nat) (fit : off + 8 ≤ (spillsArea l).bytes) :=
    fun (j : Nat) (h : j < 8) =>
      fun e => sep _ (image _ e) (.inl (sub.2 _ (Layout.word_offset sub.1 fit j h)))
  rw [live.sp]
  have low := away 0 (by change 8 ≤ 16; decide)
  simp only [BitVec.add_zero] at low
  exact ⟨low,away 8 (Nat.le_refl _)⟩

theorem join_hit {initial : Cpu}
    (v : l.Valid i) (a : l.isa = .x86_64) (sep : CodeSeparate l code)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (canonicalExit : canonical (sitePC initial.rip 65) = true)
    (hit : selected i = some j) (live : Live s l)
    (ptr : s.regs.r12 = (l.slot j).base)
    (entry : SaveEntry initial) (cur : Cursor initial 41 s) :
    let t := matched initial.rip s
    Replay initial.rip (continuation initial) s (matchedTrace initial.rip s.regs.rsp) t ∧
      Cursor initial 65 t ∧ Live t l ∧ Routed t l i ∧
      DataSame l (byteView s.mem) (byteView t.mem) ∧ Preserved l code (byteView s.mem) (byteView t.mem) := by
  obtain ⟨first,second⟩ := spills_free v a sep image live
  obtain ⟨path,dest⟩ := matched_run entry cur first second canonicalExit
  exact ⟨path,dest,⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,
    hit_route initial.rip v a sep hit ptr live.work live.sp⟩

theorem join_miss {initial : Cpu}
    (v : l.Valid i) (a : l.isa = .x86_64) (sep : CodeSeparate l code)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (miss : selected i = none) (live : Live s l)
    (ptr : s.regs.r12 = l.probeData.base)
    (entry : SaveEntry initial) (cur : Cursor initial 62 s) :
    let t := unmatched initial.rip s
    Replay initial.rip (continuation initial) s (unmatchedTrace initial.rip s.regs.rsp) t ∧
      Cursor initial 65 t ∧ Live t l ∧ Routed t l i ∧
      DataSame l (byteView s.mem) (byteView t.mem) ∧ Preserved l code (byteView s.mem) (byteView t.mem) := by
  obtain ⟨first,second⟩ := spills_free v a sep image live
  obtain ⟨path,dest⟩ := unmatched_run entry cur first second
  exact ⟨path,dest,⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,
    miss_route initial.rip v a sep miss ptr live.work live.sp⟩

end Discv5.SendMessage.X86_64
