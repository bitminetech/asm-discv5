import Proofs.Discv5SendMessageARM64Status
import ImportedProofs.Discv5SendMessage.ARM64Converge

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

variable {t : State} {status base : Address} {m : Arm64.Memory}

theorem encode_live (live : Live s l)
    (restore : PacketEncode.ARM64.Restored (encodeStart base l s) t)
    (stack : t.sp = l.childSP) :
    Live t l := by
  have reg := restore.2.2.2.1
  exact ⟨(reg 28 (by decide) (by decide)).trans live.work,
    (reg 19 (by decide) (by decide)).trans live.peer,
    (reg 20 (by decide) (by decide)).trans live.endpoint,
    (reg 23 (by decide) (by decide)).trans live.state,
    (reg 22 (by decide) (by decide)).trans live.head,stack⟩

theorem check_status {initial : State}
    (live : Live s l) (encoded : Dispatch l i m s.mem status)
    (reg : s.readReg64 .x0 = status)
    (entry : SaveEntry initial) (cur : Cursor initial 81 s) :
    let t := statusBranch initial.pc s
    Replay initial.pc (continuation initial) s (statusTrace initial.pc) t ∧
      Cursor initial (statusTarget status) t ∧
      Live t l ∧ Dispatch l i m t.mem status ∧ t.mem = s.mem := by
  obtain ⟨run,dest⟩ := status_branch entry cur
  rw [reg] at dest
  exact ⟨run,dest,⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,encoded,rfl⟩

end Discv5.SendMessage.ARM64
