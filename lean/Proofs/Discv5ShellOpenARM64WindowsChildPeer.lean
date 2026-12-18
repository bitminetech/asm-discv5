import Proofs.Discv5ShellOpenARM64WindowsAmbient
import Proofs.Discv5ShellReceiveARM64LinuxEntryPatch
import Proofs.Discv5ShellSendARM64LinuxPatch

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span)
open Discv5.ShellReceive.ARM64.Linux (patch Apart patch_readable patch_allPerm patch_image_word
  apart_suffix patch_read64 observe_pc site_of_pc aligned_fetch subspan_apart patch_fetch patch_observe)
open Discv5.ShellSend.ARM64.Linux (admits ordinaryKeep scalarPatch)

private theorem site_apart {peer base : Address} {n : Nat} (apart : Apart peer base (4*n))
    (i : Fin n) : Apart peer (base + BitVec.ofNat 64 (4*i.val)) 4 :=
  apart_suffix apart (off := 4*i.val) (by have := i.isLt; omega)

theorem sockaddr_entry_patch {s : State} {peer : Address}
    (checked : Discv5.ShellSockaddr.ARM64.Entry .windows s)
    (codeApart : Apart peer s.pc 148) (sourceApart : Apart peer (s.readReg64 .x0) 32)
    (byte : BitVec 8) : Discv5.ShellSockaddr.ARM64.Entry .windows (patch s peer byte) := by
  refine ⟨?_, checked.running, checked.codeValid, checked.inputValid, checked.outputValid, ?_, ?_,
    checked.inputApart, checked.codeApart, checked.returnOutside, checked.returnAligned, ?_, checked.stackAligned, ?_⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := checked.image i
    have same := patch_image_word byte (s := s) (site_apart codeApart i)
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · exact (patch_readable _ _ _ _ _ sourceApart).trans checked.inputRead
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.outputWrite
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.returnExecutable
  · change (s.mem.write8 peer byte).read64 (s.readReg64 .x0 + 8#64) = 4#64 ∨
      (s.mem.write8 peer byte).read64 (s.readReg64 .x0 + 8#64) = 6#64
    rw [patch_read64 _ _ _ _ (apart_suffix sourceApart (off := 8) (by decide))]
    exact checked.typedTag

private theorem sockaddr_instructions : ∀ i : Fin 37,
    admits (Discv5.ShellSockaddr.ARM64.instructions .windows)[i.val]! = true :=
  by decide +kernel

theorem sockaddr_site {entry current : State} {ins : Instr}
    (valid : Region.Valid ⟨entry.pc, 148⟩)
    (loaded : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows entry.pc current.mem)
    (fetched : (Discv5.ShellSockaddr.ARM64.program .windows entry.pc).fetchMem current.mem current.pc = some ins)
    (granted : Discv5.ShellSockaddr.ARM64.EventGranted .windows entry (Discv5.ShellSockaddr.ARM64.observe ins current)) :
    admits ins = true := by
  have aligned : entry.pc.toNat % 4 = 0 := by
    have := (loaded ⟨0, by decide⟩).1
    simpa [Discv5.ShellSockaddr.ARM64.sitePC] using this
  have inside := granted.1 0 (by decide)
  rw [observe_pc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inside
  obtain ⟨i, pc⟩ := site_of_pc (count := 37) valid aligned (aligned_fetch fetched) inside
  have decode := Discv5.ShellSockaddr.ARM64.fetch_at loaded i
  rw [show Discv5.ShellSockaddr.ARM64.sitePC entry.pc i = current.pc from pc.symm, fetched] at decode
  rw [Option.some.inj decode]
  exact sockaddr_instructions i

theorem sockaddr_image_step {entry current : State} {ins : Instr}
    (checked : Discv5.ShellSockaddr.ARM64.Entry .windows entry)
    (loaded : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows entry.pc current.mem)
    (granted : Discv5.ShellSockaddr.ARM64.EventGranted .windows entry (Discv5.ShellSockaddr.ARM64.observe ins current))
    (kind : admits ins = true) :
    Discv5.ShellSockaddr.ARM64.ImageLoaded .windows entry.pc
      ((Discv5.ShellSockaddr.ARM64.program .windows entry.pc).evalInst ins current).mem := by
  intro site
  obtain ⟨align, executable, word⟩ := loaded site
  have stable (j : Nat) (fit : j < 4) :
      ((Discv5.ShellSockaddr.ARM64.program .windows entry.pc).evalInst ins current).mem.cells
        (Discv5.ShellSockaddr.ARM64.sitePC entry.pc site + BitVec.ofNat 64 j) =
      current.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC entry.pc site + BitVec.ofNat 64 j) := by
    apply ordinaryKeep _ _ _ _ kind
    intro dest width write i index same
    have inOutput := (granted.2.2.2 dest width write).1 i index
    rw [same] at inOutput
    apply checked.codeApart _ _ inOutput
    exact ⟨4 * site.val + j, by have := site.isLt; omega, by
      rw [Discv5.ShellSockaddr.ARM64.sitePC, BitVec.add_assoc, BitVec.ofNat_add]⟩
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ stable).trans executable,
    (Discv5.ENREndpoint.ARM64.read32_same _ stable).trans word⟩

theorem sockaddr_segment_patch {entry s t : State} {trace : List Discv5.ShellSockaddr.ARM64.Observation} {peer : Address}
    (checked : Discv5.ShellSockaddr.ARM64.Entry .windows entry)
    (segment : Discv5.ShellSockaddr.ARM64.Completed .windows entry.pc (continuation entry) s trace t)
    (loaded : Discv5.ShellSockaddr.ARM64.ImageLoaded .windows entry.pc s.mem)
    (safe : ∀ o ∈ trace, Discv5.ShellSockaddr.ARM64.EventGranted .windows entry o)
    (codeApart : Apart peer entry.pc 148)
    (inputApart : Apart peer (Discv5.ShellSockaddr.ARM64.input entry) 32)
    (outputApart : Apart peer (Discv5.ShellSockaddr.ARM64.output entry) 32)
    (byte : BitVec 8) :
    Discv5.ShellSockaddr.ARM64.Completed .windows entry.pc (continuation entry)
      (patch s peer byte) trace (patch t peer byte) := by
  induction segment with
  | returned pc => exact .returned pc
  | @next current last tail ins live inside fetch rest ih =>
    have granted := safe (Discv5.ShellSockaddr.ARM64.observe ins current) (by simp)
    have kind := sockaddr_site checked.codeValid loaded fetch granted
    have fetched := (patch_fetch _ current peer byte (by
      rw [← observe_pc ins current]
      exact subspan_apart codeApart granted.1)).trans fetch
    have noRead addr width (read : (Discv5.ShellSockaddr.ARM64.observe ins current).read = some (addr,width)) :=
      subspan_apart inputApart (granted.2.2.1 addr width read).1
    have noWrite addr width (write : (Discv5.ShellSockaddr.ARM64.observe ins current).write = some (addr,width)) :=
      subspan_apart outputApart (granted.2.2.2 addr width write).1
    have commuted := scalarPatch (Discv5.ShellSockaddr.ARM64.program .windows entry.pc) current peer byte ins kind noRead noWrite
    have nextImage := sockaddr_image_step checked loaded granted kind
    have after := ih nextImage (fun o member => safe o (by simp [member]))
    change (Discv5.ShellSockaddr.ARM64.program .windows entry.pc).evalInst ins (patch current peer byte) =
      patch ((Discv5.ShellSockaddr.ARM64.program .windows entry.pc).evalInst ins current) peer byte at commuted
    rw [← commuted] at after
    rw [← patch_observe current peer byte ins]
    exact .next live inside fetched after


end Discv5.ShellOpen.ARM64.Windows
