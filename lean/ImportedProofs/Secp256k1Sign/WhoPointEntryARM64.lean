import ImportedProofs.Secp256k1Sign.WhoIgnoredARM64
import ImportedProofs.Secp256k1Sign.WhoBeginARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {l : LinkLayout} {s t u z : State} {i k : Input}
    {xs : List RequestFind.ARM64.Access}

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.RecordChange.ARM64 (linear)

theorem draw_events (l : LinkLayout) (s : State)
    (read : s.mem.canRead (s.readReg64 (.gpr 28) + 8) 8 = true) :
    decodedEvents (block l (.args .drawKey)) s =
      linear s.pc s.sp [[⟨false,s.readReg64 (.gpr 28) + 8,8⟩],[],[],[],[],[]] := by
  change decodedEvents (drawArgs .key) s = _
  rw [drawArgs,event_cons,read_word _ 20 28 8 (by decide) read,event_cons,address_effect,
    event_cons,move_effect,event_cons,imm,event_cons,add_offset,event_cons,imm]
  rfl

theorem point_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.args .publicKey)) s = linear s.pc s.sp [[],[],[],[]] := by
  rw [public_decoded,publicArgs,event_cons,imm,event_cons,add_offset,event_cons,imm,event_cons,add_offset]
  rfl

theorem key_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.test .key)) s =
      [observation s.pc (runDecoded (block l (.test .key)) s).pc s.sp
        (runDecoded (block l (.test .key)) s).sp] := rfl

def invokeEvents (l : LinkLayout) (e : Edge) (s : State) :=
  [decodedEvents (block l (.args e)) s,
    decodedEvents (block l (.call e)) (runDecoded (block l (.args e)) s)]

theorem draw_same {j : Nat} (l : LinkLayout) (a : Gate s i t) (b : Gate u k z)
    (one : waiting i = some j) (pub : SearchPublic i k) (pc : s.pc = u.pc) (sp : s.sp = u.sp)
    (read : t.mem.canRead (i.layout.scratch.base + 8) 8 = true)
    (read' : z.mem.canRead (k.layout.scratch.base + 8) 8 = true) :
    invokeEvents l .drawKey t = invokeEvents l .drawKey z := by
  rw [← a.work] at read
  rw [← b.work] at read'
  have x := draw_key t read
  have y := draw_key z read'
  have ip : (runDecoded (drawArgs .key) t).pc = s.pc + 84 := by rw [x.1,a.pc,one,BitVec.add_assoc];rfl
  have jp : (runDecoded (drawArgs .key) z).pc = u.pc + 84 := by
    rw [y.1,b.pc,← pub.waiting_eq,one,BitVec.add_assoc];rfl
  rw [invokeEvents,invokeEvents,draw_events _ _ read,draw_events _ _ read',
    show block l (.args .drawKey) = drawArgs .key from rfl,call_events _ _ s.pc _ ip,
    call_events _ _ u.pc _ jp,ip,jp,x.2.2.2.1,y.2.2.2.1,
    a.pc,b.pc,a.sp,b.sp,a.work,b.work,pc,sp,pub.context,pub.waiting_eq]

end Discv5.OnWhoareyou.ARM64
