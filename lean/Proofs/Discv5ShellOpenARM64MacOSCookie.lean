import Proofs.Discv5ShellOpenARM64MacOSLoaderFrame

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

open Discv5.Bucket.ARM64 (add_imm)

def pageReady (s : State) : State :=
  (s.writeReg64 (.gpr 17) (page s.pc + 0x9000)).advancePC

def cookieReady (owner s : State) : State :=
  ((pageReady s).writeReg64 (.gpr 17) (key owner.pc)).advancePC

def savedIndex (owner s : State) : State :=
  pushedIndex owner (cookieReady owner s)

def saveTrace (owner : State) : List Observation :=
  let r := resolverCode owner.pc
  [.user ⟨r, none, none⟩, .user ⟨r+4, none, none⟩, .user ⟨r+8, none, some (localBase owner-16,16)⟩]

theorem cookieRun (e : Entry ep owner) (fr : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = resolverCode owner.pc) (stack : s.sp = localBase owner) :
    LoaderRun owner 3 s (saveTrace owner) (savedIndex owner s) := by
  have add : (userProgram owner.pc).evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false)
      (pageReady s) = cookieReady owner s := by
    rw [show (userProgram owner.pc).evalInst (.addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false)
      (pageReady s) = _ from add_imm owner.pc (pageReady s) (.gpr 17) (.gpr 17) 0x108]
    change ((pageReady s).writeReg64 (.gpr 17) (page s.pc + 0x9000 + 0x108)).advancePC = _
    have addr : page s.pc + 0x9000 + 0x108 = key owner.pc := by
      rw [pc, resolverCode, slide_page e, slide_add, slide_add]; rfl
    rw [addr]; rfl
  have pc₁ : (pageReady s).pc = sitePC (resolverCode owner.pc) 1 := congrArg (· + 4#64) pc
  have pc₂ : (cookieReady owner s).pc = sitePC (resolverCode owner.pc) 2 := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have fr₂ : Frame owner (cookieReady owner s) := frame_same_memory rfl fr
  have loan : SystemLoan owner (cookieReady owner s) (s.sp + (-16#64)) 16 := by
    rw [stack, ← BitVec.sub_eq_add_neg]
    exact systemRegion e fr₂ (loader_write owner)
  have one := loaderStep (t := pageReady s) e fr (resolver_member owner) e.shared 0 (by decide) (by decide)
    (instr := .adr true (.gpr 17) 0x9000) (by decide +kernel)
    (by simpa [sitePC] using pc) live trivial rfl
  have two := loaderStep (s := pageReady s) e (frame_same_memory rfl fr) (resolver_member owner)
    e.shared 1 (by decide) (by decide) (instr := .addSubImm .W64 .ADD (.gpr 17) (.gpr 17) 0x108 false)
    (by decide +kernel) pc₁ live trivial add
  have three := loaderStep e fr₂ (resolver_member owner) e.shared 2 (by decide) (by decide)
    (instr := .stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) (by decide +kernel)
    pc₂ live loan (pushIndex e fr₂ stack)
  have run := (one.append two).append three
  change LoaderRun owner 3 s [.user ⟨s.pc, none, none⟩, .user ⟨(pageReady s).pc, none, none⟩,
    .user ⟨(cookieReady owner s).pc, none, some (s.sp + (-16#64),16)⟩] _ at run
  rw [pc, pc₁, pc₂, stack, ← BitVec.sub_eq_add_neg] at run
  exact run

end Discv5.ShellOpen.ARM64.MacOS
