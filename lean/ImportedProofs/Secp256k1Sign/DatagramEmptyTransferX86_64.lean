import ImportedProofs.Secp256k1Sign.DatagramEmptyPayloadX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {s t u : Cpu} {xs ys : List Observation}

theorem transfer (first : Completed entered t xs) :
    Resident (toPayload .linuxNode (normalized t)).mem ∧
      Entry grants (toPayload .linuxNode (normalized t)) ∧
      t.regs.r15 = buffers.scratch ∧ t.regs.rbx = buffers.event ∧
      familyWord t ≠ 4#64 := by
  obtain ⟨copied,pc,sp,live,kept,_⟩ := start.first.result first
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape .linuxNode cpu start.live start.endpoint
  have ctx : t.regs.r15 = buffers.scratch :=
    (congrArg (fun q : Cpu => q.regs.r15) kept).trans (ptr.trans start.scratch)
  have event : t.regs.rbx = buffers.event :=
    (congrArg (fun q : Cpu => q.regs.rbx) kept).trans (ev.trans start.event)
  have data := start.data
  rw [byte_reader] at data
  have view := data.copy_from copied
  rw [← byte_reader t] at view
  have family : familyWord t = input.sender.family := by
    rw [familyWord,ctx,byteView_read64]
    exact view.family
  obtain ⟨ip,mem,ok,regs,df⟩ := normalize_effect t cpu.rip pc live start.branch
  rw [ctx] at mem
  have src : Encoded buffers input (byteView (normalized t).mem).read8 := by
    rw [mem]
    exact (start.space.normalized start.data (by rw [byte_reader,byte_reader]; exact copied)).1
  have top : (normalized t).regs.rsp - 8 = cpu.regs.rsp - 64 := by
    rw [regs,sp,BitVec.add_sub_cancel]
    rfl
  have miss : familyWord t ≠ 4#64 := by rw [family];decide +kernel
  have here : Resident (normalized t).mem := by
    have orig := installed.copy start.first first (by decide +kernel)
    rw [normalized,if_neg miss,(family_effect t cpu.rip pc live start.branch).2.1]
    exact orig
  have go := payload here ip ok (df.trans (first.1.forward entry.dfClear)) top
    (by rw [regs];exact ctx) (by rw [regs];exact event) src
  exact ⟨go.1,go.2,ctx,event,miss⟩

theorem next : NextCopy .linuxNode grants cpu := fun _ _ h => (transfer h).2.1

end Discv5.OnDatagram.X86_64.Example
