import Proofs.Discv5ShellReceiveARM64WindowsClockPeer
import Proofs.Discv5ShellReceiveARM64LinuxEndpointPeer

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span)
open Discv5.ShellReceive.ARM64.Linux
  (Apart patch patch_fetch patch_observe supported_patch supportedKind supported_memory_frame
    observe_pc aligned_fetch site_of_pc subspan_apart patch_allPerm patch_readable)
open Discv5.ShellEndpoint.ARM64 (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

private theorem endpoint_instructions : ∀ i : Fin 34,
    supportedKind (Discv5.ShellEndpoint.ARM64.instructions .windows)[i.val]! = true :=
  by decide +kernel

theorem endpoint_site {entry current : State} {ins : Instr}
    (valid : Region.Valid ⟨entry.pc, 136⟩)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows entry.pc current.mem)
    (fetched : (Discv5.ShellEndpoint.ARM64.program .windows entry.pc).fetchMem current.mem current.pc = some ins)
    (granted : Discv5.ShellEndpoint.ARM64.Granted entry (Discv5.ShellSockaddr.ARM64.observe ins current)) :
    supportedKind ins = true := by
  have aligned : entry.pc.toNat % 4 = 0 := by
    have := (loaded 0).1
    simpa [Discv5.ShellEndpoint.ARM64.sitePC] using this
  have inside := granted.1 0 (by decide)
  rw [observe_pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inside
  obtain ⟨i, pc⟩ := site_of_pc (count := 34) valid aligned (aligned_fetch fetched) inside
  have decode := Discv5.ShellEndpoint.ARM64.fetch_at loaded i
  rw [show Discv5.ShellEndpoint.ARM64.sitePC entry.pc i = current.pc from pc.symm, fetched] at decode
  rw [Option.some.inj decode]
  exact endpoint_instructions i

theorem endpoint_image_step {entry current : State} {ins : Instr}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .windows entry)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows entry.pc current.mem)
    (granted : Discv5.ShellEndpoint.ARM64.Granted entry (Discv5.ShellSockaddr.ARM64.observe ins current))
    (kind : supportedKind ins = true) :
    Discv5.ShellEndpoint.ARM64.ImageLoaded .windows entry.pc
      ((Discv5.ShellEndpoint.ARM64.program .windows entry.pc).evalInst ins current).mem := by
  intro site
  obtain ⟨align, executable, word⟩ := loaded site
  have stable (j : Nat) (fit : j < 4) :
      ((Discv5.ShellEndpoint.ARM64.program .windows entry.pc).evalInst ins current).mem.cells
        (Discv5.ShellEndpoint.ARM64.sitePC entry.pc site + BitVec.ofNat 64 j) =
      current.mem.cells (Discv5.ShellEndpoint.ARM64.sitePC entry.pc site + BitVec.ofNat 64 j) := by
    apply supported_memory_frame _ _ _ _ kind
    intro dest width write i index same
    have inOutput := (granted.2.2.2 dest width write).1 i index
    rw [same] at inOutput
    apply checked.codeApart _ _ inOutput
    exact ⟨4 * site.val + j, by have := site.isLt; omega, by
      rw [Discv5.ShellEndpoint.ARM64.sitePC, BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ stable).trans executable,
    (Discv5.ENREndpoint.ARM64.read32_same _ stable).trans word⟩

theorem endpoint_segment_patch {entry s t : State} {trace : List Discv5.ShellSockaddr.ARM64.Observation} {peer : Address}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .windows entry)
    (segment : Discv5.ShellEndpoint.ARM64.Segment .windows entry.pc (continuation entry) s trace t)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellEndpoint.ARM64.Granted entry o)
    (codeApart : Apart peer entry.pc 136)
    (inputApart : Apart peer (Discv5.ShellEndpoint.ARM64.input entry) 24)
    (outputApart : Apart peer (Discv5.ShellEndpoint.ARM64.output entry) 32)
    (byte : BitVec 8) :
    Discv5.ShellEndpoint.ARM64.Segment .windows entry.pc (continuation entry)
      (patch s peer byte) trace (patch t peer byte) := by
  induction segment with
  | nil => exact .nil _
  | @next current last tail ins live inside fetch rest ih =>
    have granted := safe (Discv5.ShellSockaddr.ARM64.observe ins current) (by simp)
    have kind := endpoint_site checked.codeValid loaded fetch granted
    have fetched := (patch_fetch _ current peer byte (by
      rw [← observe_pc ins current]
      exact subspan_apart codeApart granted.1)).trans fetch
    have noRead addr width (read : (Discv5.ShellSockaddr.ARM64.observe ins current).read = some (addr,width)) :=
      subspan_apart inputApart (granted.2.2.1 addr width read).1
    have noWrite addr width (write : (Discv5.ShellSockaddr.ARM64.observe ins current).write = some (addr,width)) :=
      subspan_apart outputApart (granted.2.2.2 addr width write).1
    have commuted := supported_patch (Discv5.ShellEndpoint.ARM64.program .windows entry.pc) current peer byte ins kind noRead noWrite
    have nextImage := endpoint_image_step checked loaded granted kind
    have after := ih nextImage (fun o member => safe o (by simp [member]))
    rw [← commuted] at after
    rw [← patch_observe current peer byte ins]
    exact .next live inside fetched after

theorem endpoint_segment_of_complete {base link : Address} {s t : State} {trace : List Discv5.ShellSockaddr.ARM64.Observation}
    (run : Discv5.ShellEndpoint.ARM64.Completed .windows base link s trace t) :
    Discv5.ShellEndpoint.ARM64.Segment .windows base link s trace t := by
  induction run with
  | returned => exact .nil _
  | next live inside fetch _ ih => exact .next live inside fetch ih


theorem endpoint_loaded_patch {s : State} {pc peer : Address}
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows pc s.mem)
    (apart : Apart peer pc 136) (byte : BitVec 8) :
    Discv5.ShellEndpoint.ARM64.ImageLoaded .windows pc (patch s peer byte).mem := by
  intro slot
  obtain ⟨aligned, executable, word⟩ := loaded slot
  have bytes := Discv5.ShellReceive.ARM64.Linux.apart_suffix (off := 4 * slot.val) (k := 4) apart (by have := slot.isLt; omega)
  refine ⟨aligned, (patch_allPerm _ _ _ _ _ _).trans executable, ?_⟩
  exact (Discv5.ShellReceive.ARM64.Linux.patch_read32 _ peer _ byte bytes).trans word

theorem endpoint_child_patch {api table socket deadline owner s t peer trace}
    (_entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (pc : s.pc = endpointPC owner.pc)
    (native : Discv5.ShellEndpoint.ARM64.Entry .windows s)
    (source : Reads owner s (s.readReg64 .x0) 24) (target : Writes owner s (s.readReg64 .x1) 32)
    (byte : BitVec 8)
    (run : Discv5.ShellEndpoint.ARM64.Completed .windows s.pc (continuation s) s trace t) :
    Discv5.ShellEndpoint.ARM64.Entry .windows (patch s peer byte) ∧
      Discv5.ShellEndpoint.ARM64.Completed .windows s.pc (continuation s)
        (patch s peer byte) trace (patch t peer byte) := by
  have codeLinked : (⟨s.pc, 136⟩ : Region) ∈ linkedCode owner := by
    rw [pc]
    have size : (Discv5.ShellEndpoint.ARM64.image .windows).length = 136 := by decide +kernel
    simp [linkedCode, size]
  have codeApart := peer_region away (region := ⟨s.pc, 136⟩) (by simp [codeLinked]) native.codeValid
  have inputApart := away.read source
  have outputApart := away.write target
  have loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows
      (patch s peer byte).pc (patch s peer byte).mem :=
    endpoint_loaded_patch native.imageLoaded codeApart byte
  have patched : Discv5.ShellEndpoint.ARM64.Entry .windows (patch s peer byte) :=
    { native with
      imageLoaded := loaded
      inputRead := (patch_readable _ _ _ _ _ inputApart).trans native.inputRead
      outputWrite := (patch_allPerm _ _ _ _ _ _).trans native.outputWrite
      returnExecutable := (patch_allPerm _ _ _ _ _ _).trans native.returnExecutable }
  have safe := ((Discv5.ShellEndpoint.ARM64.prove .windows).memorySafety _ _ _ native run).1
  have segment := endpoint_segment_patch native (endpoint_segment_of_complete run) native.imageLoaded safe
    codeApart inputApart outputApart byte
  have atReturn := ((Discv5.ShellEndpoint.ARM64.prove .windows).abi _ _ _ native run).2.1
  exact ⟨patched, segment.finish atReturn⟩

end Discv5.ShellReceive.ARM64.Windows
