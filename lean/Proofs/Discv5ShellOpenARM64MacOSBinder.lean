import Proofs.Discv5ShellOpenARM64MacOSCookie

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

def resolverPage (s : State) : State :=
  (s.writeReg64 (.gpr 16) (page s.pc + 0x5000)).advancePC

def resolverReady (s : State) : State :=
  ((resolverPage s).writeReg64 (.gpr 16) host.resolver).advancePC

def binderEnd (s : State) : State := (resolverReady s).setPC host.resolver

def binderTrace (base : Address) : List Observation :=
  let r := resolverCode base
  [.user ⟨r+12, none, none⟩, .user ⟨r+16, some (resolverSlot base,8), none⟩, .user ⟨r+20, none, none⟩]

theorem binderRun (e : Entry ep owner) (fr : Frame owner s)
    (live : s.status = .Running) (pc : s.pc = resolverCode owner.pc + 12) :
    LoaderRun owner 3 s (binderTrace owner.pc) (binderEnd s) := by
  let u := resolverPage s
  let z := resolverReady s
  have member : binderRegion owner ∈ protectedData owner := by simp [protectedData]
  have uPC : u.pc = sitePC (resolverCode owner.pc) 4 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have zPC : z.pc = sitePC (resolverCode owner.pc) 5 := by
    change u.pc + 4#64 = _
    rw [uPC,sitePC,BitVec.add_assoc]; rfl
  have addr : u.readReg64 (.gpr 16) + 56 = resolverSlot owner.pc := by
    change page s.pc + 0x5000 + 56 = _
    rw [pc, resolverCode, slide_add, slide_page e, slide_add, slide_add]; rfl
  have loan : ReadLoan owner u (u.readReg64 (.gpr 16) + 56) 8 := by
    rw [addr]
    exact readRegion e (s := u) (frame_same_memory rfl fr) (r := binderRegion owner)
      (by simp [readableRegions, member])
  have data : u.mem.read64 (u.readReg64 (.gpr 16) + 56) = host.resolver := by
    rw [addr]
    exact (read64_same _ (protectedRead e fr member)).trans e.bindTarget
  have load : (userProgram owner.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 56)) u = z := by
    change (if !(u.mem.canRead (u.readReg64 (.gpr 16) + 56) 8) then _ else _) = _
    rw [loan.2]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Memory.readSized, State.writeReg]
    rw [data]; rfl
  have one := loaderStep (t := u) e fr (resolver_member owner) e.shared 3 (by decide) (by decide)
    (instr := .adr true (.gpr 16) 0x5000) (by decide +kernel) pc live trivial rfl
  have two := loaderStep e (s := u) (frame_same_memory rfl fr) (resolver_member owner) e.shared
    4 (by decide) (by decide) (instr := .ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) 56))
    (by decide +kernel) uPC live loan load
  have three := loaderStep e (s := z) (t := binderEnd s) (frame_same_memory rfl fr)
    (resolver_member owner) e.shared 5 (by decide) (by decide) (instr := .br (.gpr 16))
    (by decide +kernel) zPC live trivial rfl
  have run := (one.append two).append three
  change LoaderRun owner 3 s [.user ⟨s.pc, none, none⟩,
    .user ⟨u.pc, some (u.readReg64 (.gpr 16) + 56,8), none⟩,
    .user ⟨z.pc, none, none⟩] _ at run
  rw [pc, uPC, zPC, addr] at run
  exact run

end Discv5.ShellOpen.ARM64.MacOS
