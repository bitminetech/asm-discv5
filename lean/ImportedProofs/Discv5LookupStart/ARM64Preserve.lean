import ImportedProofs.Discv5LookupStart.ARM64CheckCaller
import ImportedProofs.Discv5LookupStart.ARM64CheckEqual
import ImportedProofs.Discv5LookupStart.ARM64CheckFind
import ImportedProofs.Discv5LookupStart.ARM64CheckCloser
import ImportedProofs.Discv5LookupStart.ARM64CheckCopy
import ImportedProofs.Discv5LookupStart.ARM64Locate

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem decode_of_fetch {p : Program} {m : Memory}
    (fetch : p.fetchMem m a = some op) : decode (m.read32 a) = some op := by
  unfold Program.fetchMem at fetch
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  exact fetch

theorem instruction_safe (entry : Entry initial) (same : OutsideWrites initial s)
    (fetch : (program initial.pc).fetchMem s.mem s.pc = some op)
    (grant : Granted initial (observe initial.pc s op)) : Safe initial s op := by
  obtain ⟨aligned,⟨r,mem,hit⟩,dec⟩ := fetched_original entry same fetch grant
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · have alignedBase : initial.pc.toNat % 4 = 0 := by
      have h := (entry.callerImage 0).1
      change (initial.pc+0#64).toNat % 4 = 0 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨j,pc⟩ := instruction_index (n := 73) alignedBase aligned hit
    have actual := decode_of_fetch (fetch_image entry.callerImage j)
    rw [pc] at dec
    have eq := Option.some.inj (dec.symm.trans actual)
    subst op
    exact caller_safe j pc grant
  · have alignedBase : (equalAddress initial.pc).toNat % 4 = 0 := by
      have h := (entry.equalImage 0 (by decide)).1
      change ((equalAddress initial.pc)+0#64).toNat % 4 = 0 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨j,pc⟩ := instruction_index (n := 11) alignedBase aligned hit
    have actual := decode_of_fetch (Model.ByteEqual.ARM64.fetch_instruction entry.equalImage j.val j.isLt)
    rw [pc] at dec
    have eq := Option.some.inj (dec.symm.trans actual)
    subst op
    exact equal_safe j pc grant
  · have alignedBase : (findAddress initial.pc).toNat % 4 = 0 := by
      have h := (entry.findImage 0).1
      change ((findAddress initial.pc)+0#64).toNat % 4 = 0 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨j,pc⟩ := instruction_index (n := 33) alignedBase aligned hit
    have actual := decode_of_fetch (CandidateFind.ARM64.fetch_image entry.findImage j)
    rw [pc] at dec
    have eq := Option.some.inj (dec.symm.trans actual)
    subst op
    exact find_safe j pc grant
  · have alignedBase : (closerAddress initial.pc).toNat % 4 = 0 := by
      have h := (entry.closerImage 0).1
      change ((closerAddress initial.pc)+0#64).toNat % 4 = 0 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨j,pc⟩ := instruction_index (n := 17) alignedBase aligned hit
    have actual := decode_of_fetch (Model.Closer.ARM64.fetch_at entry.closerImage j)
    rw [pc] at dec
    have eq := Option.some.inj (dec.symm.trans actual)
    subst op
    exact closer_safe j pc grant
  · have alignedBase : (copyAddress initial.pc).toNat % 4 = 0 := by
      have h := (entry.copyImage 0).1
      change ((copyAddress initial.pc)+0#64).toNat % 4 = 0 at h
      rwa [BitVec.add_zero] at h
    obtain ⟨j,pc⟩ := instruction_index (n := 12) alignedBase aligned hit
    have actual := decode_of_fetch (Copy.ARM64.image_fetch entry.copyImage j)
    rw [pc] at dec
    have eq := Option.some.inj (dec.symm.trans actual)
    subst op
    exact copy_safe j pc grant

theorem insert_fixed {ys : List Access} (entry : Entry initial)
    (run : Completed initial t ys) : fixedRegs t = fixedRegs initial := by
  have granted := (ARM64.discv5_candidate_insert.equal.memorySafety _ _ _ entry run).1
  have path := run.1
  suffices aux : ∀ (u : State) (es : List Access), Replay initial.pc (returnPC initial) u es t →
      OutsideWrites initial u → (∀ e ∈ es, Granted initial e) → fixedRegs t = fixedRegs u from
    aux initial ys path (fun _ _ => rfl) granted
  clear granted path run
  intro u es replay
  induction replay with
  | done => exact fun _ _ => rfl
  | next live inside fetched tail ih =>
    intro same legal
    obtain ⟨fixed,stable⟩ := instruction_safe entry same fetched (legal _ List.mem_cons_self)
    exact (ih (fun q miss => (stable q miss).trans (same q miss))
      (fun e h => legal e (List.mem_cons_of_mem _ h))).trans fixed

end Discv5.CandidateInsert.ARM64
