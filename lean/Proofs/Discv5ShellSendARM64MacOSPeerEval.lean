import Proofs.Discv5ShellSendARM64MacOSPeers
import Proofs.Discv5ShellSendARM64WindowsPatch

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellSend.ARM64.Windows (Away cellsPatch)
open Discv5.ENREndpoint.ARM64 (canRead_same read32_same)

set_option maxRecDepth 7000

def patch (s : State) (a : Address) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)

def admits (ins : Instr) : Bool :=
  match ins with
  | .ldrLit .W32 false .. | .tbz .. => true
  | _ => Discv5.ShellSend.ARM64.Windows.admits ins

theorem supportedCaller : ∀ i : Site, admits instructions[i.val]! = true := by decide +kernel

theorem supportedStub (name : Import) :
    ∀ i : Fin (stubInstructions name).length, admits (stubInstructions name)[i.val] = true := by
  cases name <;> decide +kernel

theorem supportedHelper (name : Import) :
    ∀ i : Fin (helperInstructions name).length, admits (helperInstructions name)[i.val] = true := by
  cases name <;> decide +kernel

theorem supportedCommon : ∀ i : Fin commonInstructions.length,
    admits commonInstructions[i.val] = true := by decide +kernel

theorem supportedChild : ∀ i : Fin Discv5.ShellSockaddr.Profile.macos.words.length,
    admits (Discv5.ShellSockaddr.ARM64.instructions .macos)[i.val]! = true := by decide +kernel

theorem observePatch (ins : Instr) (s : State) (a : Address) (b : BitVec 8) :
    observe ins (patch s a b) = observe ins s := by
  unfold observe
  split
  · rfl
  · exact Discv5.ShellSend.ARM64.Windows.ordinaryObservationPatch _ _ _ _

private theorem literalPeer (p : Program) (s : State) (a : Address) (b : BitVec 8)
    (rt : Reg) (off : Address) (away : Away a (observe (.ldrLit .W32 false rt off) s).read) :
    p.evalInst (.ldrLit .W32 false rt off) (patch s a b) =
      patch (p.evalInst (.ldrLit .W32 false rt off) s) a b := by
  let first := s.pc + off
  have bytes := cellsPatch s.mem a first b 4 (away _ _ rfl)
  have perm := canRead_same first 4 bytes
  have val := read32_same first bytes
  change (if !(patch s a b).mem.canRead first 4 then _ else _) =
    patch (if !s.mem.canRead first 4 then _ else _) a b
  rw [show (patch s a b).mem.canRead first 4 = s.mem.canRead first 4 from perm]
  split
  · rfl
  · change (((patch s a b).writeReg .W32 rt ((patch s a b).mem.read32 first |>.zeroExtend 64)).advancePC) =
      patch ((s.writeReg .W32 rt ((s.mem.read32 first).zeroExtend 64)).advancePC) a b
    rw [show (patch s a b).mem.read32 first = s.mem.read32 first from val]
    rfl

theorem evalPatch (p : Program) (s : State) (a : Address) (b : BitVec 8) (ins : Instr)
    (valid : admits ins = true) (read : Away a (observe ins s).read)
    (write : Away a (observe ins s).write) :
    p.evalInst ins (patch s a b) = patch (p.evalInst ins s) a b := by
  cases ins
  case ldrLit w signed rt off =>
    cases w <;> cases signed <;> try contradiction
    exact literalPeer p s a b rt off read
  case tbz w nonzero rt position offset =>
    let take := (s.readReg64 rt).getLsbD position == nonzero
    change (if take then _ else _) = patch (if take then _ else _) a b
    by_cases yes : take = true
    · rw [if_pos yes, if_pos yes]
      rfl
    · rw [if_neg yes, if_neg yes]
      rfl
  all_goals exact Discv5.ShellSend.ARM64.Windows.scalarPatch p s a b _ valid read write

end Discv5.ShellSend.ARM64.MacOS
