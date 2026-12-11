import Proofs.Discv5ShellReceiveARM64LinuxSaved

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def rounded (len : Address) : Address := (len + 63#64) &&& (-8#64)

theorem rounded_value (len : Address) (bound : len.toNat ≤ 1280) :
    (rounded len).toNat = 56 + len.toNat + tailPadding len.toNat := by
  have all : ∀ n : Fin 1281, (rounded (BitVec.ofNat 64 n.val)).toNat =
    56 + n.val + tailPadding n.val := by decide +kernel
  simpa only [BitVec.ofNat_toNat] using all ⟨len.toNat, Nat.lt_succ_of_le bound⟩

def datagramLen (t : State) : State := putEvent t 48 22
def datagramAdd (t : State) : State :=
  ((datagramLen t).writeReg64 (.gpr 9) (t.readReg64 (.gpr 22) + 63#64)).advancePC
def datagramRound (t : State) : State :=
  ((datagramAdd t).writeReg64 (.gpr 9) (rounded (t.readReg64 (.gpr 22)))).advancePC
def datagramSize (t : State) : State := putEvent (datagramRound t) 0 9
def datagramKind (t : State) : State := ((datagramSize t).writeReg64 (.gpr 10) 1).advancePC
def datagramHeader (t : State) : State := putEvent (datagramKind t) 8 10

theorem datagram_header {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (position : t.pc = pcAt s.pc 62) :
    ∃ trace, Replay s t trace [] (datagramHeader t) ∧ trace.length = 6 ∧
      Frame s (datagramHeader t) ∧ (datagramHeader t).pc = pcAt s.pc 68 := by
  obtain ⟨r62, lenFrame⟩ := event_store e stable running eventAddr position 48 (by decide) 22 (by decide +kernel)
  have p63 : (datagramLen t).pc = pcAt s.pc 63 := by
    change t.pc + 4#64 = _
    rw [position]
    exact pc_step (by decide)
  have add : (userProgram s.pc).evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 22) 63 false) (datagramLen t) =
      datagramAdd t := Discv5.Bucket.ARM64.add_imm s.pc (datagramLen t) (.gpr 9) (.gpr 22) 63
  have r63 := retire e (u := datagramLen t) lenFrame p63 running (by decide +kernel) (by decide) add
  have p64 : (datagramAdd t).pc = pcAt s.pc 64 := by
    change (datagramLen t).pc + 4#64 = _
    rw [p63]
    exact pc_step (by decide)
  have mask : (userProgram s.pc).evalInst (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8#64)) (datagramAdd t) =
      datagramRound t := rfl
  have r64 := retire e (u := datagramAdd t) lenFrame p64 running (by decide +kernel) (by decide) mask
  have p65 : (datagramRound t).pc = pcAt s.pc 65 := by
    change (datagramAdd t).pc + 4#64 = _
    rw [p64]
    exact pc_step (by decide)
  obtain ⟨r65, sizeFrame⟩ := event_store e (t := datagramRound t) lenFrame running eventAddr p65
    0 (by decide) 9 (by decide +kernel)
  have p66 : (datagramSize t).pc = pcAt s.pc 66 := by
    change (datagramRound t).pc + 4#64 = _
    rw [p65]
    exact pc_step (by decide)
  have r66 := retire e (u := datagramSize t) sizeFrame p66 running (by decide +kernel) (by decide)
    (show (userProgram s.pc).evalInst (.moveWide .W64 .MOVZ (.gpr 10) 1 0) (datagramSize t) = datagramKind t from rfl)
  have p67 : (datagramKind t).pc = pcAt s.pc 67 := by
    change (datagramSize t).pc + 4#64 = _
    rw [p66]
    exact pc_step (by decide)
  obtain ⟨r67, headerFrame⟩ := event_store e (t := datagramKind t) sizeFrame running eventAddr p67
    8 (by decide) 10 (by decide +kernel)
  have p68 : (datagramHeader t).pc = pcAt s.pc 68 := by
    change (datagramKind t).pc + 4#64 = _
    rw [p67]
    exact pc_step (by decide)
  exact ⟨_, ((((r62.append r63).append r64).append r65).append r66).append r67, rfl, headerFrame, p68⟩

end Discv5.ShellReceive.ARM64.Linux
