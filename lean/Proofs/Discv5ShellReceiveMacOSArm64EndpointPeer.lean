import Proofs.Discv5ShellReceiveMacOSArm64PeerFrame
import Proofs.Discv5ShellReceiveMacOSArm64ChildPrefix

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)
open Discv5.ShellEndpoint.ARM64 (continuation)

private theorem endpoint_instructions : ∀ i : Fin 34,
    supportedKind (Discv5.ShellEndpoint.ARM64.instructions .macos)[i.val]! = true :=
  by decide +kernel

theorem subspan_apart {a p : Address} {n : Nat} (apart : Apart a p n) {q : Address} {width : Nat}
    (span : Span p n q width) : Apart a q width := by
  intro i inside
  obtain ⟨j, bounded, addr⟩ := span i inside
  rw [addr]
  exact apart j bounded

theorem endpoint_site {entry current : State} {ins : Instr}
    (valid : Region.Valid ⟨entry.pc, 136⟩)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .macos entry.pc current.mem)
    (fetched : (Discv5.ShellEndpoint.ARM64.program .macos entry.pc).fetchMem current.mem current.pc = some ins)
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
    (checked : Discv5.ShellEndpoint.ARM64.Entry .macos entry)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .macos entry.pc current.mem)
    (granted : Discv5.ShellEndpoint.ARM64.Granted entry (Discv5.ShellSockaddr.ARM64.observe ins current))
    (kind : supportedKind ins = true) :
    Discv5.ShellEndpoint.ARM64.ImageLoaded .macos entry.pc
      ((Discv5.ShellEndpoint.ARM64.program .macos entry.pc).evalInst ins current).mem := by
  intro site
  obtain ⟨align, executable, word⟩ := loaded site
  have stable (j : Nat) (fit : j < 4) :
      ((Discv5.ShellEndpoint.ARM64.program .macos entry.pc).evalInst ins current).mem.cells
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
    (checked : Discv5.ShellEndpoint.ARM64.Entry .macos entry)
    (segment : Discv5.ShellEndpoint.ARM64.Segment .macos entry.pc (continuation entry) s trace t)
    (loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .macos entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellEndpoint.ARM64.Granted entry o)
    (codeApart : Apart peer entry.pc 136)
    (inputApart : Apart peer (Discv5.ShellEndpoint.ARM64.input entry) 24)
    (outputApart : Apart peer (Discv5.ShellEndpoint.ARM64.output entry) 32)
    (byte : BitVec 8) :
    Discv5.ShellEndpoint.ARM64.Segment .macos entry.pc (continuation entry)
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
    have commuted := supported_patch (Discv5.ShellEndpoint.ARM64.program .macos entry.pc) current peer byte ins kind noRead noWrite
    have nextImage := endpoint_image_step checked loaded granted kind
    have after := ih nextImage (fun o member => safe o (by simp [member]))
    rw [← commuted] at after
    rw [← patch_observe current peer byte ins]
    exact .next live inside fetched after

theorem endpoint_prefix_patch {start last : State} {trace : List Discv5.ShellSockaddr.ARM64.Observation}
    {peer : Address} (entry : Discv5.ShellEndpoint.ARM64.Entry .macos start)
    (run : Discv5.ShellEndpoint.ARM64.Segment .macos start.pc (continuation start) start trace last)
    (code : Apart peer start.pc 136)
    (input : Apart peer (Discv5.ShellEndpoint.ARM64.input start) 24)
    (output : Apart peer (Discv5.ShellEndpoint.ARM64.output start) 32) (value : BitVec 8) :
    Discv5.ShellEndpoint.ARM64.Segment .macos start.pc (continuation start)
      (patch start peer value) trace (patch last peer value) :=
  endpoint_segment_patch entry run entry.imageLoaded
    (Endpoint.prefix_scope entry run).2 code input output value

end Discv5.ShellReceive.MacOS.ARM64
