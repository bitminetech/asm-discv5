import Proofs.Discv5ShellOpenARM64MacOSNativePeer

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 420000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

open Discv5.ShellReceive.ARM64.Linux (Apart patch patch_fetch patch_readable patch_addr
  patch_observe supported_patch patch_read32 patch_read64 patch_write64)

theorem loader_eval_patch {peer : Address} {ins : Instr} (away : Peer owner peer)
    (shape : LoaderInstruction ins) (loan : LoaderLoan owner s ins) (byte : BitVec 8) :
    (userProgram owner.pc).evalInst ins (patch s peer byte) =
      patch ((userProgram owner.pc).evalInst ins s) peer byte := by
  cases shape
  case jump => rfl
  case index =>
    have apart : Apart peer (s.pc + 8) 4 := away.read loan
    change execLdrLit .W32 .W32 false (.gpr 16) 8 (patch s peer byte) =
      patch (execLdrLit .W32 .W32 false (.gpr 16) 8 s) peer byte
    simp only [execLdrLit, patch, State.setMem, MemWidth.bytes, Memory.readSized,
      patch_readable _ _ _ _ _ apart, patch_read32 _ _ _ _ apart]
    split <;> rfl
  all_goals
    apply supported_patch _ _ _ _ _ rfl
    all_goals
      intro p n seen
      simp only [Discv5.ShellSockaddr.ARM64.observe] at seen
      try contradiction
      all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj seen)
      all_goals first | exact away.read loan | exact away.system loan

theorem loader_loan_patch {peer : Address} {ins : Instr} (away : Peer owner peer)
    (shape : LoaderInstruction ins) (loan : LoaderLoan owner s ins) (byte : BitVec 8) :
    LoaderLoan (patch owner peer byte) (patch s peer byte) ins := by
  cases shape with
  | save => exact system_loan_patch (s := owner) (t := s) loan peer byte
  | index | load => exact read_loan_patch (t := s) away loan byte
  | address16 | address17 | jump | direct | cookie => exact True.intro

omit host in
theorem access_patch {peer : Address} {ins : Instr}
    (s : State) (shape : LoaderInstruction ins) (byte : BitVec 8) :
    loaderAccess (patch s peer byte) ins = loaderAccess s ins := by
  cases shape <;> rfl

theorem LoaderRun.commute {peer n trace} (away : Peer owner peer) (byte : BitVec 8)
    (run : LoaderRun owner n s trace t) :
    LoaderRun (patch owner peer byte) n (patch s peer byte) trace (patch t peer byte) := by
  induction run with
  | done => exact .done _
  | @next s t u n events ins running live code fetch shape loan step tail ih =>
    have apart := code.apart (fun r member => away.1 r (by simp [member]))
    have eval := loader_eval_patch away shape loan byte
    rw [step] at eval
    have one := LoaderRun.next (owner := patch owner peer byte) (s := patch s peer byte) ins running live code
      ((patch_fetch (userProgram owner.pc) s peer byte apart).trans fetch) shape
      (loader_loan_patch away shape loan byte) eval ih
    rwa [access_patch _ shape] at one

theorem Dispatch.commute {trace peer} (away : Peer owner peer) (byte : BitVec 8)
    (run : Dispatch owner c op s trace t) :
    Dispatch (patch owner peer byte) c op (patch s peer byte) trace (patch t peer byte) := by
  cases run with
  | bound ready run => exact .bound ready (run.commute away byte)
  | @lazy z _ pending run attach =>
    have stack := away.read attach.read
    have top : Apart peer z.sp 8 := fun i hi => stack i (by omega)
    have next : Apart peer (z.sp + 8) 8 :=
      Discv5.ShellReceive.ARM64.Linux.apart_suffix stack (off := 8) (by decide)
    have entry : ResolverEntry (patch owner peer byte) (patch z peer byte) op :=
      ⟨attach.running, attach.target, attach.stack, attach.aligned,
       (patch_read64 _ _ _ _ top).trans attach.index,
       (patch_read64 _ _ _ _ next).trans attach.cookie,
       read_loan_patch away attach.read byte, system_loan_patch attach.write peer byte⟩
    have same : patch (resolved owner.pc c op z) peer byte =
        resolved (patch owner peer byte).pc c op (patch z peer byte) := by
      simp only [patch, resolved, State.setMem, patch_write64 _ _ _ _ _ (away.system attach.write)]
    rw [same]
    have result := Dispatch.lazy (c := c) pending (run.commute away byte) entry
    exact result

end Discv5.ShellOpen.ARM64.MacOS
