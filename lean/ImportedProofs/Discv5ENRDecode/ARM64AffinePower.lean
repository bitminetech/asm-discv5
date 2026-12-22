import ImportedProofs.Discv5ENRDecode.ARM64AffineFrame

namespace Discv5.ENRDecode.ARM64.Affine

open Arm64
open Crypto.Secp256k1.PointAffine Crypto.Secp256k1.PointAffine.ARM64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Curve (after take_span)

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

variable {b : BitVec 64} {s u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.ARM64.Imported (stack_preserving_sp dataAccesses)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)

private theorem seed_stores (s : State) :
    (decodedEvents initializeOne s).flatMap (fun e => (observationAccesses e).writes) =
      (keccakFrameSpan 0 32).map ((s.sp + 32#64) + ·) := by
  let t := execInstWithSvc noSyscalls initializeOne[0] s
  let u := execInstWithSvc noSyscalls initializeOne[1] t
  have pt : t.sp = s.sp := stack_preserving_sp initializeOne[0] s (by decide +kernel)
  have pu : u.sp = s.sp := (stack_preserving_sp initializeOne[1] t (by decide +kernel)).trans pt
  change (observationAccesses (instructionObservation initializeOne[1] t)).writes ++
    ((observationAccesses (instructionObservation initializeOne[2] u)).writes ++ []) = _
  simp [initializeOne,observationAccesses,instructionObservation,dataAccesses,evalAddrMode,
    accessBytes,keccakFrameSpan,pt,pu,BitVec.add_assoc,List.map_map]
  rfl

theorem enter_access (s : State) (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady mark known ((entryEvents s).map observationAccesses) ∧
    availableSpan mark (after known (entryEvents s)) ((openFrame s).sp + 32#64) 32 := by
  constructor
  · apply keccakReadyNoReads
    intro e member
    rcases List.mem_append.mp member with init | power
    · rcases List.mem_append.mp init with first | seed
      · exact wrapperNoRead_events (ops := enter ++ savePointers) (by decide +kernel) _ _ first
      · exact wrapperNoRead_events (ops := initializeOne) (by decide +kernel) _ _ seed
    · rcases List.mem_append.mp power with arg | jump
      · exact wrapperNoRead_events (ops := powerArguments) (by decide +kernel) _ _ arg
      · rw [List.mem_singleton.mp jump]
        rfl
  · intro j fit _
    have hit : (openFrame s).sp + 32#64 + BitVec.ofNat 64 j ∈
        (decodedEvents initializeOne (openFrame s)).flatMap (fun e => (observationAccesses e).writes) := by
      rw [seed_stores]
      exact List.mem_map.mpr ⟨0#64 + BitVec.ofNat 64 j, List.mem_map_of_mem (List.mem_range.mpr fit),
        by rw [BitVec.zero_add]⟩
    obtain ⟨e,m,w⟩ := List.mem_flatMap.mp hit
    exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ m)),w⟩)

structure Data (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  point : availableSpan mark known (s.readReg64 .x0) 96
  table : availableSpan mark known (modulusTable b).base 104
  exponent : availableSpan mark known (exponentTable b).base 32

theorem through_access (c : Invocation b s) (d : Data mark known b s)
    (child : Crypto.Secp256k1.ModPow.ARM64.Invocation (powerBase b))
    (cpu : child.cpu = powerView b (powerEntry s)) (through : ThroughPower b s u) :
    let tr := entryEvents s ++ child.trace
    ReplayReady mark known (tr.map observationAccesses) ∧
    availableSpan mark (after known tr) u.sp 32 ∧
    availableSpan mark (after known tr) (u.sp + 32#64) 32 := by
  obtain ⟨_,opened,seed,entry⟩ := c.enter_power
  obtain ⟨ready,one⟩ := enter_access s mark known
  have input : child.cpu.readReg64 .x0 = s.readReg64 .x0 + 64#64 := by
    rw [cpu]
    change (powerEntry s).readReg64 .x0 = _
    rw [entry.input,seed.frame.input,opened.input]
  have exp : child.cpu.readReg64 .x1 = (exponentTable b).base := by rw [cpu]; exact entry.exponent
  have pool : child.cpu.readReg64 .x2 = (modulusTable b).base := by
    rw [cpu]
    change (powerEntry s).readReg64 .x2 = _
    rw [entry.modulus,seed.frame.modulus,opened.modulus]
    rfl
  have dst : child.cpu.readReg64 .x3 = u.sp := by
    rw [cpu]
    change (powerEntry s).readReg64 .x3 = _
    rw [entry.output,seed.frame.stack,opened.stack,through.sp]
  have table : availableSpan mark known (modulusTable b).base 72 :=
    fun j fit => d.table j (by omega)
  obtain ⟨power,writes⟩ := powInvocationReady child mark (after known (entryEvents s))
    (by rw [input]; exact availableSpan_after (take_span d.point 64 32 (by decide)) _)
    (by rw [exp]; exact availableSpan_after d.exponent _)
    (by rw [pool]; exact availableSpan_after table _)
  rw [dst] at writes
  rw [opened.stack,← through.sp] at one
  dsimp only
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨ready,power⟩,fun j fit _ => writes j fit,availableSpan_after one _⟩

end Discv5.ENRDecode.ARM64.Affine
