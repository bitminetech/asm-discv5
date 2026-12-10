import Proofs.Discv5SetEndpointRISCV64CopyPeer
import Proofs.Discv5SetEndpointRISCV64StorePeer
import Proofs.Discv5SetEndpointRISCV64PeerSegment

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem entry_replay_patch {p : Placement} {initial s t : Machine} {base stop peer : Address} {byte : BitVec 8}
    {trace : List Discv5.EntrySet.RISCV64.Access}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer)
    (run : Discv5.EntrySet.RISCV64.Replay (entrySetPC base) stop s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (.entrySet e))
    (alignment : ∀ e ∈ trace, WordEventAligned (.entrySet e)) :
    PeerSegment base (link initial) peer byte s t (trace.map Event.entrySet) ∧
      Frame p initial t := by
  induction run with
  | done =>
    refine ⟨?_,frame⟩
    intro n u fit part
    have zero : n = 0 := by simp at fit; omega
    subst n
    cases part with | done => exact .done _
  | @next s u t tail i pc inside originalFetch originalDecode retired rest ih =>
    have h := entry_site_result entry frame pc retired (grants _ List.mem_cons_self) (alignment _ List.mem_cons_self)
    obtain ⟨tailRun,endFrame⟩ := ih h.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))
      (fun e mem => alignment e (List.mem_cons_of_mem _ mem))
    have patchedFrame := patch_stable (byte := byte) frame.stable outside.1
    have extensions := entry.platform.profile (patchRAM s peer byte) patchedFrame.1
    have fetched := entry_fetch_patch (byte := byte) entry frame outside i pc
    have decoded := Discv5.EntrySet.RISCV64.decoded (patchRAM s peer byte) extensions.1 extensions.2.2.1 extensions.2.2.2 extensions.2.1
      (Discv5.EntrySet.RISCV64.listed i)
    have step := h.patch peer byte outside
    have retireEq : retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
        (Discv5.EntrySet.RISCV64.siteAt i).instr =
        Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
          (Discv5.EntrySet.RISCV64.siteAt i).instr := by
      simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,
        entry_execute (Discv5.EntrySet.RISCV64.listed i)]
      rfl
    rw [retireEq] at step
    have away : s.regs.get? .PC ≠ some (link initial) := by
      rw [pc]
      exact fun eq => entry_away entry i (Option.some.inj eq)
    have orig : NativeObservation base s _ u := .entrySet i pc originalFetch originalDecode retired
    have first := PeerSegment.single orig away (.entrySet i pc fetched decoded step)
    exact ⟨first.append (.next away orig.step (.done _)) tailRun,endFrame⟩
  | @copy s u t copied tail offset linked pc inside callerLink executed returned rest ih =>
    obtain ⟨copyRun,after,cut⟩ := copy_retires_patch (stop := link initial) (byte := byte) entry frame outside executed.retires
      (fun e mem => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,mem,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    let f := fun e => Event.entrySet (Discv5.EntrySet.RISCV64.copyAccess e)
    have head : PeerSegment base (link initial) peer byte s u (copied.map f) := by
      intro n middle fit part
      rw [←List.map_drop]
      exact copy_exact_observations entry (cut n middle (by simpa using fit) part)
    have native := copy_guarded (copy_away entry) executed.retires
    refine ⟨?_,endFrame⟩
    simpa only [List.map_append,List.map_map,Function.comp_def] using
      head.append (by simpa using native) tailRun

theorem Replay.patchObservations {p : Placement} {initial s t : Machine} {base peer : Address} {byte : BitVec 8}
    {trace : List Event} (entry : Entry p initial base) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer)
    (run : Replay p base (link initial) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base e)
    (alignment : ∀ e ∈ trace, WordEventAligned e) :
    PeerSegment base (link initial) peer byte s t trace ∧ Frame p initial t := by
  induction run with
  | done =>
    refine ⟨?_,frame⟩
    intro n u fit part
    have zero : n = 0 := by simp at fit; omega
    subst n
    cases part with | done => exact .done _
  | @next s u t tail i pc inside originalFetch originalDecode retired rest ih =>
    have h := caller_site_result entry frame pc retired (grants _ List.mem_cons_self) (alignment _ List.mem_cons_self)
    obtain ⟨tailRun,endFrame⟩ := ih h.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))
      (fun e mem => alignment e (List.mem_cons_of_mem _ mem))
    have patchedFrame := patch_stable (byte := byte) frame.stable outside.1
    have extensions := entry.platform.profile (patchRAM s peer byte) patchedFrame.1
    have fetched := caller_fetch_patch (byte := byte) entry frame outside i pc
    have decoded := Discv5.SetEndpoint.RISCV64.decoded (patchRAM s peer byte) extensions.1 extensions.2.1 (listed i)
    have away : s.regs.get? .PC ≠ some (link initial) := by
      rw [pc]
      exact fun eq => inside (Option.some.inj eq)
    have orig : NativeObservation base s _ u := .caller i pc originalFetch originalDecode retired
    have first := PeerSegment.single orig away (.caller i pc fetched decoded (h.patch peer byte outside))
    exact ⟨first.append (.next away orig.step (.done _)) tailRun,endFrame⟩
  | @entrySet s u t child tail offset linked pc inside callerLink ready executed returned rest ih =>
    obtain ⟨childRun,after⟩ := entry_replay_patch (byte := byte) entry frame outside executed.1
      (fun e member => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
      (fun e member => alignment _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    have head := entry_guarded (entry_away entry) (copy_away entry) executed.1
    exact ⟨childRun.append (by simpa using head) tailRun,endFrame⟩
  | @storeBE s u t child tail pc inside callerLink ready executed returned rest ih =>
    obtain ⟨after,_,patchChild⟩ := store_replay_frame frame ready executed
      (fun e member => grants _ (List.mem_append_left _ (List.mem_map.mpr ⟨e,member,rfl⟩)))
    obtain ⟨tailRun,endFrame⟩ := ih after
      (fun e mem => grants e (List.mem_append_right _ mem))
      (fun e mem => alignment e (List.mem_append_right _ mem))
    have head := store_guarded (store_away entry) executed.retires
    have first := store_cut entry executed.retires (patchChild peer byte outside)
    exact ⟨first.append (by simpa using head) tailRun,endFrame⟩

theorem completed_peer_suffix_with_alignment {p : Placement} {initial s t : Machine} {base peer : Address}
    {byte : BitVec 8} {trace : List Event} {n : Nat}
    (entry : Entry p initial base) (done : Completed p base initial t trace)
    (actual : NativeRun (link initial) initial n s) (outside : PeerOutside p initial base peer)
    (alignment : ∀ e ∈ trace, WordEventAligned e) :
    ObservedNativeRun base (link initial) (patchRAM s peer byte) (trace.drop n) (patchRAM t peer byte) := by
  have checked := (done.1.patchObservations entry (.refl _ _) (byte := byte) outside
    (completed_count_and_grants entry done).2 alignment).1
  exact checked n s ((done.1.guarded entry).prefix_bound actual done.2) actual

end Discv5.SetEndpoint.RISCV64
