import ImportedProofs.Discv5ReseedRISCV64.Trace
import ImportedProofs.Discv5ReseedRISCV64.Copy

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 20000
set_option maxHeartbeats 6800000

def nativeCopyObservation (event : Discv5.Copy.RISCV64.Access) : List Access :=
  (event.granules.map fun g => Access.fetch g.1 g.2) ++
    (event.read.map fun a => Access.read a .byte).toList ++
    (event.write.map fun a => Access.write a .byte).toList

open Discv5.Copy.RISCV64 (Entry Call SamePublic Retires codeRegion input output outputBacking) in
theorem copyObservation_public {p : CopyLayout} {base : Addr}
    {s t s' t' : RegisterMachine} {left right : List Discv5.Copy.RISCV64.Access}
    (ea : Entry p base s) (eb : Entry p base t) (pub : SamePublic s t)
    (a : Call base s s' left) (b : Call base t t' right) :
    left.flatMap nativeCopyObservation = right.flatMap nativeCopyObservation := by
  exact congrArg (fun ev => ev.flatMap nativeCopyObservation)
    (_root_.RISCV64.discv5_copy.equal.publicTrace p base s t s' t' left right ea eb pub a b).1

open Discv5.Copy.RISCV64 (Placement Entry Call SamePublic Retires codeRegion input output outputBacking) in
theorem copyObservation_peer {p : CopyLayout} {base peer : Addr}
    {s mid t : RegisterMachine} {trace pre post : List Discv5.Copy.RISCV64.Access}
    {byte : BitVec 8} (entry : Entry p base s) (call : Call base s t trace)
    (before : Retires base s pre mid) (after : Retires base mid post t) (split : trace = pre ++ post)
    (ordinary : p.ordinary peer) (code : ∀ a, (codeRegion base).Contains a → p.physical a ≠ peer)
    (src : ∀ a, (input s).Contains a → p.physical a ≠ peer)
    (dst : ¬outputBacking p s peer.toNat) :
    Retires base (Discv5.StoreBE.RISCV64.patchRAM mid peer byte) post
      (Discv5.StoreBE.RISCV64.patchRAM t peer byte) :=
  _root_.RISCV64.discv5_copy.equal.concurrency p base s t trace entry call mid pre post
    before after split peer byte ordinary code src dst

open Discv5.Copy.RISCV64 (codeRegion input output) in
def CopyObservationGranted (p : CopyLayout) (base : Addr) (s : RegisterMachine) : Access → Prop
  | .fetch addr width =>
    Discv5.RISCV64.LinuxRAM.Span (codeRegion base) addr width ∧
      ∀ j, j < width → p.executable (addr + BitVec.ofNat 64 j)
  | .read addr width => width = .byte ∧ (input s).Contains addr ∧ p.readable addr
  | .write addr width => width = .byte ∧ (output s).Contains addr ∧ p.writable addr

open Discv5.Copy.RISCV64 (Entry Call) in
/-- Every observation imported from the native Copy run is inside the
registered code, input, or private output grant, including fetch granules. -/
theorem copyObservation_safe {p : CopyLayout} {base : Addr} {s t : RegisterMachine}
    {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base s) (call : Call base s t events) :
    ∀ a ∈ events.flatMap nativeCopyObservation, CopyObservationGranted p base s a := by
  obtain ⟨fetch,read,write,_,_⟩ :=
    _root_.RISCV64.discv5_copy.equal.memorySafety p base s t events entry call
  intro access member
  obtain ⟨event, known, observation⟩ := List.mem_flatMap.mp member
  simp only [nativeCopyObservation, List.mem_append] at observation
  rcases observation with (code | load) | store
  · obtain ⟨g, granted, rfl⟩ := List.mem_map.mp code
    exact fetch event known g granted
  · cases h : event.read with
    | none => simp [h] at load
    | some addr =>
      simp [h] at load
      subst access
      exact ⟨rfl, read addr (List.mem_filterMap.mpr ⟨event,known,h⟩)⟩
  · cases h : event.write with
    | none => simp [h] at store
    | some addr =>
      simp [h] at store
      subst access
      exact ⟨rfl, write addr (List.mem_filterMap.mpr ⟨event,known,h⟩)⟩

end Discv5.Reseed.RISCV64
