import Proofs.Discv5ShellOpenARM64MacOSDispatch

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

open Discv5.Bucket.ARM64 (write64_outside)

theorem lazy_stable (e : Entry ep owner) (s : State) (op : Operation) {a : Address}
    (outside : ¬ (loaderFrame owner).Contains a) :
    (lazyEnd owner s op).mem.cells a = s.mem.cells a := by
  let p := (loaderFrame owner).base
  let z := cookieReady owner (preSave owner s op)
  change ((s.mem.write64 p (z.readReg64 (.gpr 16))).write64 (p+8) (z.readReg64 (.gpr 17))).cells a = _
  rw [write64_outside, write64_outside]
  · rintro ⟨i, hi, rfl⟩
    apply outside
    simpa only [BitVec.add_zero] using loader_span e (off := 0) (n := 8) (by decide) i hi
  · rintro ⟨i, hi, rfl⟩
    exact outside (loader_span e (off := 8) (n := 8) (by decide) i hi)

theorem pointer_inside (e : Entry ep owner) (op : Operation) {i : Nat} (hi : i < 8) :
    (pointerRegion owner op).Contains (pointer owner.pc op + BitVec.ofNat 64 i) :=
  offset_in (e.regions _ (by simp [pointer_read])) hi

theorem api_stable (e : Entry ep owner) (s : State) (c : Environment) (op : Operation) {a : Address}
    (stack : ¬ (loaderFrame owner).Contains a) (slot : ¬ (pointerRegion owner op).Contains a) :
    (atApi owner s c op).mem.cells a = s.mem.cells a := by
  unfold atApi
  split
  · change ((lazyEnd owner s op).mem.write64 (pointer owner.pc op) (host.exportPC op)).cells a = _
    rw [write64_outside, lazy_stable e s op stack]
    rintro ⟨i, hi, rfl⟩
    exact slot (pointer_inside e op hi)
  · rfl

theorem api_caller (e : Entry ep owner) (s : State) (c : Environment) (op : Operation)
    {r : Region} (member : r ∈ callerWrites owner) {a : Address} (inside : r.Contains a) :
    (atApi owner s c op).mem.cells a = s.mem.cells a :=
  api_stable e s c op (fun hit => e.systemApart _ (loader_write owner) _ member a hit inside)
    (fun hit => e.systemApart _ (pointer_write owner op) _ member a hit inside)

theorem api_frame (e : Entry ep owner) (fr : Frame owner s) (c : Environment) (op : Operation) :
    Frame owner (atApi owner s c op) := by
  unfold atApi
  split
  · exact frame_same_memory rfl (frame_write (lazy_frame e fr op) (pointer owner.pc op)
      (host.exportPC op) (fun _ hi =>
        ⟨_, List.mem_append_right _ (pointer_write owner op), pointer_inside e op hi⟩))
  · exact frame_same_memory rfl fr

theorem api_working {v} (e : Entry ep owner) (w : Working owner s v) (c : Environment) (op : Operation) :
    Working owner (atApi owner s c op) v := by
  refine ⟨api_frame e w.frame c op, saved_after w.saved ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => api_caller e s c op (by simp [callerWrites]) (saved_in_frame e i hi)
  · unfold atApi; split <;> exact w.running
  · unfold atApi; split
    · change localBase owner - 16#64 + 16#64 = _
      exact BitVec.sub_add_cancel _ _
    · exact w.stack
  · unfold atApi; split <;> exact w.inputAddr
  · unfold atApi; split <;> exact w.contextAddr
  · unfold atApi; split <;> exact w.eventAddr
  · rw [← w.surface]
    funext k
    exact read64_same _ (fun _ hi => api_caller e s c op (k.caller owner) (k.within e hi))
  · intro i lo hi
    exact (api_caller e s c op (r := context owner) (by simp [callerWrites])
      (offset_in (e.regions _ (by simp [readableRegions])) hi)).trans (w.tail i lo hi)

end Discv5.ShellOpen.ARM64.MacOS
