import ImportedProofs.Discv5SendMessage.X86_64Retained
import ImportedProofs.Discv5SendMessage.X86_64Return

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 660000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open PacketEncode.X86_64 (fixedRegs)

private theorem pushed_fixed (s : Cpu) (pc link : Address) :
    fixedRegs ((s.push .q link).setRip pc) = fixedRegs s := rfl

theorem firstState_platform (s : Cpu) (l : Layout) :
    fixedRegs (firstState s l) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,firstState,flagged,contextState,frameState,afterPush,movePC,putWord,
    Cpu.setRip,Cpu.setReg,Cpu.setFlags,Flags.sub,Flags.fromResult]

theorem sendIv_platform (base : Address) (s : Cpu) :
    fixedRegs (sendIv base s) = fixedRegs s := rfl

theorem sendSource_platform (base : Address) (s : Cpu) :
    fixedRegs (sendSource base s) = fixedRegs s := rfl

theorem sendFind_platform (base : Address) (s : Cpu) :
    fixedRegs (sendFind base s) = fixedRegs s := rfl

theorem selectSlot_platform (base : Address) (s : Cpu) :
    fixedRegs (selectSlot base s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,selectSlot,sessionBranch,saveSlot,testSlot,movePC,Flags.logic,Flags.fromResult]

theorem updated_platform (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Cpu) :
    fixedRegs (updated base l i j s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,updated,stampUpdate,sequenceUpdate,movePC,putWord,incremented,
    Flags.inc,Flags.add,Flags.fromResult]

theorem sendCount_platform (base : Address) (s : Cpu) :
    fixedRegs (sendCount base s) = fixedRegs s := rfl

theorem sendSuffix_platform (base : Address) (s : Cpu) :
    fixedRegs (sendSuffix base s) = fixedRegs s := rfl

theorem matched_platform (base : Address) (s : Cpu) :
    fixedRegs (matched base s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,matched,movePC,putWord]

theorem sendNonce_platform (base : Address) (s : Cpu) :
    fixedRegs (sendNonce base s) = fixedRegs s := rfl

theorem sendKey_platform (base : Address) (s : Cpu) :
    fixedRegs (sendKey base s) = fixedRegs s := rfl

theorem probeHeader_platform (base work : Address) (s : Cpu) :
    fixedRegs (probeHeader base work s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,probeHeader,movePC,putWord]

theorem sendProbe_platform (base : Address) (s : Cpu) :
    fixedRegs (sendProbe base s) = fixedRegs s := rfl

theorem unmatched_platform (base : Address) (s : Cpu) :
    fixedRegs (unmatched base s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,unmatched,movePC,putWord]

theorem encodeStart_platform (base : Address) (l : Layout) (s : Cpu) :
    fixedRegs (encodeStart base l s) = fixedRegs s := by
  unfold encodeStart sendEncode
  rw [pushed_fixed]
  dsimp only [fixedRegs,Crypto.X86_64.platformState,outputHeader,movePC,putWord]

theorem statusBranch_platform (base : Address) (s : Cpu) :
    fixedRegs (statusBranch base s) = fixedRegs s := by
  dsimp only [fixedRegs,Crypto.X86_64.platformState,statusBranch,Discv5.ChallengeFind.X86_64.testRax,Flags.logic,Flags.fromResult]

theorem sendSend_platform (base : Address) (s : Cpu) :
    fixedRegs (sendSend base s) = fixedRegs s := rfl

end Discv5.SendMessage.X86_64
