import Proofs.Discv5SendMessageX86_64Status
import ImportedProofs.Discv5SendMessage.X86_64Converge

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

variable {t : Cpu} {status base : Address} {m : Arm64.Memory}

theorem encode_live (live : Live s l)
    (restore : PacketEncode.X86_64.Restored (encodeStart base l s) t)
    (stack : t.regs.rsp = (spillsArea l).base) :
    Live t l := by
  obtain ⟨peer,endpoint,_,head,state,work⟩ := restore.2.2.2.1
  exact ⟨work.trans live.work,peer.trans live.peer,endpoint.trans live.endpoint,
    state.trans live.state,head.trans live.head,stack⟩

theorem check_status {initial : Cpu}
    (live : Live s l) (encoded : Dispatch l i m (byteView s.mem) status)
    (reg : s.regs.rax = status)
    (entry : SaveEntry initial) (cur : Cursor initial 74 s)
    (canonicalExit : canonical (sitePC initial.rip 79) = true) :
    let t := statusBranch initial.rip s
    Replay initial.rip (continuation initial) s (statusTrace initial.rip) t ∧
      Cursor initial (statusTarget status) t ∧
      Live t l ∧ Dispatch l i m (byteView t.mem) status ∧ (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨run,dest⟩ := status_branch entry cur canonicalExit
  rw [reg] at dest
  exact ⟨run,dest,⟨live.work,live.peer,live.endpoint,live.state,live.head,live.sp⟩,encoded,rfl⟩

end Discv5.SendMessage.X86_64
