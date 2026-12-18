import Proofs.Discv5ShellOpenARM64MacOSBinding
import Proofs.Discv5ShellOpenMacOS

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
variable {v : Surface}

def InScratch (s : State) (a : Address) : Prop :=
  ∃ k : Nat, 64 ≤ k ∧ k < 196 ∧ a = localBase s + BitVec.ofNat 64 k

omit host in
theorem patch_inside (s : State) (c : Environment) (op : Operation) (ep : UDPEndpoint)
    (h : Socket) (item : Address × UInt8)
    (hit : item ∈ writes c.toExchange (request (scratch s) ep h op)) :
    InScratch s item.1 := by
  obtain ⟨a,b⟩ := item
  obtain ⟨_,p,q,_,kind,within⟩ := writesInside _ _ hit
  cases op <;> cases kind
  rcases within with ⟨i,eq⟩ | ⟨i,eq⟩
  · exact ⟨64 + i.val, by omega, by omega, by rw [eq, scratch, BitVec.ofNat_add]; exact BitVec.add_assoc ..⟩
  · exact ⟨192 + i.val, by omega, by omega, by rw [eq, scratch, BitVec.ofNat_add]; exact BitVec.add_assoc ..⟩

omit host in
theorem patch_stable (m : Memory) (bytes : List (Address × UInt8)) (a : Address)
    (away : ∀ pair ∈ bytes, a ≠ pair.1) : (applyWrites m bytes).cells a = m.cells a := by
  induction bytes generalizing m with
  | nil => rfl
  | cons item tail ih =>
    have ne := away item (by simp)
    exact (ih (m.write8 item.1 item.2.toBitVec) (fun p hit => away p (by simp [hit]))).trans
      (by simp [Memory.write8, ne])

private theorem stack_byte (e : Entry ep s) (w : Working s u v)
    (a : Address) (byte : UInt8) (inside : InScratch s a) :
    Working s (u.setMem (u.mem.write8 a byte.toBitVec)) v := by
  obtain ⟨k, lo, hi, rfl⟩ := inside
  let p := localBase s + BitVec.ofNat 64 k
  have belongs : (frame s).Contains p := Discv5.Bucket.ARM64.offset_in
    (e.regions (frame s) (by simp [writableRegions, callerWrites])) (by change k < 208; omega)
  have write (a : Address) (ne : a ≠ p) : (u.mem.write8 p byte.toBitVec).cells a = u.mem.cells a := by
    simp [Memory.write8, ne]
  have fr := frame_bytes w.frame p [byte.toBitVec] (by
    intro j fit
    have zero : j = 0 := by change j < 1 at fit; omega
    subst j
    exact ⟨frame s, by simp [writableRegions, callerWrites], by simpa using belongs⟩)
  have saved : Saved s (u.setMem (u.mem.write8 p byte.toBitVec)) := by
    apply saved_after w.saved
    intro i hi'
    apply write
    intro same
    exact saved_not_scratch (s := s) (off := k) (width := 1) hi' lo (by omega)
      ⟨0, by decide, by simpa [p] using same⟩
  exact w.stackOnly e fr saved
    (fun a away => write a (fun eq => away (eq.symm ▸ belongs))) rfl rfl rfl rfl rfl

theorem patch_frame (e : Entry ep s) (w : Working s u v)
    (bytes : List (Address × UInt8)) (inside : ∀ pair ∈ bytes, InScratch s pair.1) :
    Working s (u.setMem (bytes.foldl (fun m p => m.write8 p.1 p.2.toBitVec) u.mem)) v := by
  induction bytes generalizing u with
  | nil => exact w
  | cons item tail ih =>
    have step := stack_byte e w item.1 item.2 (inside item (by simp))
    exact ih step (fun pair hit => inside pair (by simp [hit]))



theorem errno_write (s : State) : errnoRegion ∈ systemWrites s := by simp [systemWrites]

theorem errno_inside (e : Entry ep s) {i : Nat} (hi : i < 4) :
    errnoRegion.Contains (host.tls + BitVec.ofNat 64 i) :=
  offset_in (e.regions _ (by simp [readableRegions])) hi

theorem tls_stable (m : Memory) (value : BitVec 32) (a : Address)
    (away : ¬ errnoRegion.Contains a) (e : Entry ep s) :
    (m.write32 host.tls value).cells a = m.cells a := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (by
    rintro ⟨i, hi, rfl⟩
    exact away (errno_inside e hi))

end Discv5.ShellOpen.ARM64.MacOS
