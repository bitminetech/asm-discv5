import Proofs.Discv5ShellOpenARM64MacOSPatches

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

open Discv5.ShellClose.Linux (Socket)
variable {v : Surface} {h : Socket}

theorem errno_away (e : Entry ep s) {r : Region} (member : r ∈ callerWrites s) {a : Address}
    (hit : r.Contains a) : ¬ errnoRegion.Contains a :=
  fun inside => e.systemApart _ (errno_write s) _ member a inside hit

theorem tls_working (e : Entry ep s) (w : Working s u v) (value : BitVec 32) :
    Working s (u.setMem (u.mem.write32 host.tls value)) v := by
  have frameOK := frame_write32 w.frame host.tls value
    (fun _ hi => ⟨_, List.mem_append_right _ (errno_write s), errno_inside e hi⟩)
  refine ⟨frameOK, saved_after w.saved ?_, w.running, w.stack, w.inputAddr,
    w.contextAddr, w.eventAddr, ?_, ?_⟩
  · exact fun i hi => tls_stable _ _ _ (errno_away e (by simp [callerWrites]) (saved_in_frame e i hi)) e
  · rw [← w.surface]
    funext i
    exact read64_same _ (fun _ hi =>
      tls_stable _ _ _ (errno_away e (i.caller s) (i.within e hi)) e)
  · intro i lo hi
    exact (tls_stable u.mem value _ (errno_away e (r := context s) (by simp [callerWrites])
      (offset_in (e.regions _ (by simp [readableRegions])) hi)) e).trans (w.tail i lo hi)

theorem resume_working (e : Entry ep s) (w : Working s u v)
    (args : arguments u op = request (scratch s) ep h op) (c : Environment) :
    Working s (resume c op u) v := by
  have edits := patch_frame e w _ (patch_inside s c op ep h)
  have out := tls_working e edits (errno c.toExchange op)
  refine out.same ?_ w.running rfl rfl rfl rfl
  unfold resume
  rw [args]
  rfl

theorem resume_slot (e : Entry ep s) (c : Environment)
    (args : arguments u op = request (scratch s) ep h op) (k : Operation) :
    UntouchedSlot s u (resume c op u) k := by
  apply read64_same
  intro i hi
  have inside := pointer_inside e k hi
  let bytes := writes c.toExchange (arguments u op)
  let a := pointer s.pc k + BitVec.ofNat 64 i
  change ((applyWrites u.mem bytes).write32 host.tls _).cells a = _
  rw [tls_stable _ _ a ((e.loaderApart k).2.1 _ inside) e]
  apply patch_stable
  intro pair hit eq
  unfold bytes at hit
  rw [args] at hit
  obtain ⟨j, _, hj, pos⟩ := patch_inside s c op ep h pair hit
  have inFrame : (frame s).Contains a := by
    rw [eq,pos]
    exact offset_in (e.regions _ (by simp [readableRegions])) (by change j < 208; omega)
  exact e.systemApart _ (pointer_write s k) _ (by simp [callerWrites]) _ inside inFrame

theorem api_other (e : Entry ep s) (c : Environment) (u : State) (op k : Operation) (ne : k ≠ op) :
    UntouchedSlot s u (atApi s u c op) k :=
  read64_same _ (fun _ hi => api_stable e u c op
    ((e.loaderApart k).1 _ (pointer_inside e k hi))
    ((e.loaderApart k).2.2 op ne _ (pointer_inside e k hi)))

end Discv5.ShellOpen.ARM64.MacOS
