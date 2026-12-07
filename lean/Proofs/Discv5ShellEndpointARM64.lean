import Proofs.Discv5ShellEndpointARM64Authority
import Proofs.Discv5ShellEndpointARM64Result

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation SameCells)
open Discv5.ENREndpoint.ARM64 (read32_same read64_same)

private theorem complete {profile : Profile} {s t : State} {trace : List Observation}
    (entry : Entry profile s) (done : Completed profile s.pc (continuation s) s trace t) :
    t = nativeState profile s ∧ trace = nativeTrace profile s :=
  done.unique (run entry).1

private theorem reference_status (value : Sockaddr) : (reference value).1 =
    if value.family = 2#16 then 1 else if value.family = 10#16 then 1 else 0 := by
  rw [reference_words]
  by_cases four : value.family = 2#16
  · simp only [if_pos four]
  · by_cases six : value.family = 10#16
    · simp only [if_neg four, if_pos six]
      split <;> rfl
    · simp only [if_neg four, if_neg six]

private theorem status_public {profile : Profile} {s u : State} (pub : SamePublic profile s u) :
    (nativeState profile s).readReg64 .x0 = (nativeState profile u).readReg64 .x0 := by
  rw [(state_result profile s).1, (state_result profile u).1, reference_status, reference_status]
  exact congrArg (fun tag : BitVec 16 => if tag = 2#16 then 1 else if tag = 10#16 then 1 else 0) pub.tag

private theorem leased_fields {profile : Profile} {s u : State} (pub : SamePublic profile s u)
    (loan : Leased s u) : fields profile s = fields profile u := by
  have slice (off width : Nat) (fit : off + width ≤ 24) :
      SameCells s.mem u.mem (input s + BitVec.ofNat 64 off) width := by
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loan.2.1 (off+i) (by omega)
  have octet (off : Nat) (fit : off < 24) :
      s.mem.read8 (input s + BitVec.ofNat 64 off) = u.mem.read8 (input s + BitVec.ofNat 64 off) := by
    unfold Memory.read8
    rw [loan.2.1 off fit]
  unfold fields
  rw [← pub.source, pub.tag, octet 2 (by decide), octet 3 (by decide),
    read32_same _ (slice 4 4 (by decide)), read64_same _ (slice 8 8 (by decide)),
    read64_same _ (slice 16 8 (by decide))]

theorem prove (profile : Profile) : Equal (requirements profile) where
  reference := by
    intro s t trace entry done
    rw [(complete entry done).1]
    exact state_result profile s
  abi := by
    intro s t trace entry done
    rw [(complete entry done).1]
    exact native_abi entry
  memorySafety := by
    intro s t trace entry done
    obtain ⟨rfl, rfl⟩ := complete entry done
    exact ⟨grant_trace entry, (run entry).2⟩
  termination := by
    intro s entry
    have path := (run entry).1
    exact ⟨nativeState profile s, nativeTrace profile s, path, trace_bound profile s,
      fun _ _ other => other.unique path⟩
  concurrency := by
    intro s u t trace left right pub loan done
    obtain ⟨rfl, rfl⟩ := complete left done
    rw [trace_public pub]
    refine ⟨nativeState profile u, (run right).1, state_result profile u, (run right).2, ?_⟩
    rw [(state_result profile s).2, (state_result profile u).2, leased_fields pub loan]
  publicTrace := by
    intro s u t v trace other left right pub done ran
    rw [(complete left done).2, (complete right ran).2, trace_public pub]
  disclosure := by
    intro s u t v trace other left right pub done ran
    obtain ⟨rfl, rfl⟩ := complete left done
    obtain ⟨rfl, rfl⟩ := complete right ran
    exact ⟨trace_public pub, status_public pub, (run left).2, (run right).2⟩
  timing := by
    intro cost s u t v trace other left right pub done ran
    rw [(complete left done).2, (complete right ran).2, trace_public pub]
  effects := by
    intro s t trace entry done
    rw [(complete entry done).1]
    exact native_effects profile s

end Discv5.ShellEndpoint.ARM64
