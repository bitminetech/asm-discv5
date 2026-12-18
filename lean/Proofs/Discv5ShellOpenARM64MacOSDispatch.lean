import Proofs.Discv5ShellOpenARM64MacOSBinder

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

def preSave (owner s : State) (op : Operation) := helperEnd owner (stubEnd owner s op) op
def lazyEnd (owner s : State) (op : Operation) := binderEnd (savedIndex owner (preSave owner s op))
def atApi (owner s : State) (c : Environment) (op : Operation) :=
  if host.unresolved op then resolved owner.pc c op (lazyEnd owner s op) else stubEnd owner s op

theorem lazy_frame (e : Entry ep owner) (fr : Frame owner s) (op : Operation) :
    Frame owner (lazyEnd owner s op) :=
  frame_same_memory rfl (pushed_frame_ok e
    (s := cookieReady owner (preSave owner s op)) (frame_same_memory rfl fr))

theorem attached (e : Entry ep owner) (fr : Frame owner s) (op : Operation)
    (live : s.status = .Running) : ResolverEntry owner (lazyEnd owner s op) op := by
  have final := lazy_frame e fr op
  have pair := pushed_values owner (cookieReady owner (preSave owner s op))
  exact ⟨live, rfl, rfl, loader_aligned e, pair.1.trans (indexValue owner (stubEnd owner s op) op),
    pair.2, readRegion e final (loader_read owner), systemRegion e final (pointer_write owner op)⟩

theorem dispatchRun (e : Entry ep owner) (fr : Frame owner s) (c : Environment) (op : Operation)
    (slot : UntouchedSlot owner owner s op) (live : s.status = .Running)
    (pc : s.pc = stub owner.pc op) (stack : s.sp = localBase owner) :
    Dispatch owner c op s (loaderTrace owner.pc (localBase owner) op) (atApi owner s c op) := by
  have run := stubRun e fr op slot live pc
  cases pending : host.unresolved op with
  | false =>
    simp only [loaderTrace, atApi, pending, Bool.false_eq_true, if_false, List.append_nil]
    exact .bound pending run
  | true =>
    have start : (stubEnd owner s op).pc = helper owner.pc op := by
      change initialTarget owner.pc op = _
      simp [initialTarget, pending]
    have help := helperRun (s := stubEnd owner s op) e (frame_same_memory rfl fr) op live start
    have save := cookieRun (s := preSave owner s op) e (frame_same_memory rfl fr) live rfl stack
    have pos : (savedIndex owner (preSave owner s op)).pc = resolverCode owner.pc + 12 := by
      change resolverCode owner.pc + 4#64 + 4#64 + 4#64 = _
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    have bind := binderRun (s := savedIndex owner (preSave owner s op)) e (frame_same_memory rfl (lazy_frame e fr op)) live pos
    have route := ((run.append help).append save).append bind
    simp only [loaderTrace, atApi, pending, if_true]
    exact Dispatch.lazy pending route (attached e fr op live)

end Discv5.ShellOpen.ARM64.MacOS
