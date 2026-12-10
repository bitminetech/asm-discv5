import Proofs.Discv5SessionPutX86_64Image

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

theorem find_observer_agrees (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.SessionFind.X86_64.instructions) :
    observe s i = Discv5.SessionFind.X86_64.observe s i := by
  simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem equal_observer_agrees (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) :
    observe s i = Discv5.SessionFind.X86_64.observe s i := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

def copyObservation (o : Discv5.Copy.X86_64.Observation) : Access :=
  ⟨o.fetch, o.width, o.read, o.write.map (fun p => (p, 1))⟩

theorem copy_observer_agrees (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.Copy.X86_64.instructions) :
    observe s i = copyObservation (Discv5.Copy.X86_64.observe s i) := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h <;> subst i <;>
    simp [Discv5.Copy.X86_64.loadCounter, Discv5.Copy.X86_64.copyBytes,
      Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret,
      observe, copyObservation, Discv5.Copy.X86_64.observe]
  all_goals split <;> rfl

theorem copy_decode_member {bytes : List UInt8} {i : Instr}
    (decoded : Discv5.Copy.X86_64.decode bytes = some i) :
    i ∈ Discv5.Copy.X86_64.instructions := by
  unfold Discv5.Copy.X86_64.decode at decoded
  repeat' split at decoded <;> simp_all [Discv5.Copy.X86_64.instructions]

theorem copy_fetch_member {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch base s = some i) :
    i ∈ Discv5.Copy.X86_64.instructions := by
  unfold Discv5.Copy.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · exact copy_decode_member fetched
  · simp at fetched

theorem copy_fetch_agrees {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.Copy.X86_64.fetch (copyTarget base) s = some i) :
    fetch base s = some i := by
  have off : (s.rip - copyTarget base).toNat ∈ Discv5.Copy.X86_64.offsets := by
    unfold Discv5.Copy.X86_64.fetch at fetched
    dsimp only at fetched
    split at fetched
    · assumption
    · contradiction
  have out : ¬(s.rip - base).toNat < Image.x86_64.length := by
    simp only [Discv5.Copy.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at off
    rcases off with h | h | h | h
    all_goals
      have hb := congrArg (BitVec.ofNat 64) h
      simp only [BitVec.ofNat_toNat] at hb
      have hp := congrArg (copyTarget base + ·) hb
      simp only [BitVec.setWidth_eq, BitVec.add_comm (copyTarget base), BitVec.sub_add_cancel] at hp
      rw [hp]
      change ¬(((_ + (base - 6960#64)) - base).toNat < 198)
      clear fetched h hb hp s i
      have cancel (x : BitVec 64) : x + (base - 6960#64) - base = x - 6960#64 := by
        have rearr : x + (base - 6960#64) = (x - 6960#64) + base := by
          simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_comm base (-6960#64)]
        rw [rearr, BitVec.add_sub_cancel]
      rw [cancel]
      decide
  have inside : (s.rip - copyTarget base).toNat < Discv5.Copy.Image.x86_64.length := by
    simp only [Discv5.Copy.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at off
    change (s.rip - copyTarget base).toNat < 9
    omega
  unfold fetch
  dsimp only
  rw [if_neg out, if_pos inside]
  exact fetched

theorem copy_replay_lift {base stop : Address} {s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires (copyTarget base) stop s events t) :
    Replay base stop s (events.map copyObservation) t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live away fetched rest ih =>
      have agree := copy_observer_agrees u i (copy_fetch_member fetched)
      simpa only [List.map_cons, ← agree] using Replay.next live away (copy_fetch_agrees fetched) ih

end Discv5.SessionPut.X86_64
