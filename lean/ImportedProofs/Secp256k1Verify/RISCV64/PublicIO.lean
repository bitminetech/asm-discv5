import ImportedProofs.Secp256k1Verify.RISCV64.PublicFailures

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Access reg_zero)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Secp256k1LiftX.RISCV64 (fragment_trace)

set_option maxRecDepth 22000
set_option maxHeartbeats 14000000

theorem publish_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (dst : s.reg 20 = t.reg 20) : publishTrace s = publishTrace t := by
  have same : PublicFlow [0,2,20] s t := by
    refine ⟨pc, ?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact sp
    · exact dst
  have writing : observations publish s = observations publish t := fragment_trace same (by decide +kernel)
  have a := publish_effect s
  have b := publish_effect t
  have nextPC : (published s).pc = (published t).pc := by
    unfold published
    rw [a.pc,b.pc,pc]
  have nextSP : (published s).reg 2 = (published t).reg 2 := by
    unfold published
    rw [a.saved _ (by decide),b.saved _ (by decide),sp]
  unfold publishTrace
  rw [writing,leave_public nextPC nextSP]

theorem SamePublic.read_r {s t u v : CPU} (shared : SamePublic s t)
    (left : LiftReturned s u) (right : LiftReturned t v)
    (okL : u.reg 10 = 0#64) (okR : v.reg 10 = 0#64) : rPrefixTrace u = rPrefixTrace v := by
  have pc : u.pc = v.pc := by rw [left.pc,right.pc,shared.pc]
  have a := reject_effect u
  have b := reject_effect v
  have nextPC : (reject.step u).pc = (reject.step v).pc := by rw [a.1,b.1,okL,okR,pc]
  have clearPC : (accepted u).pc = (accepted v).pc := by
    change (clearResult.step (reject.step u)).pc = (clearResult.step (reject.step v)).pc
    rw [(clear_effect _).2.2,(clear_effect _).2.2,nextPC]
  have keep (x : CPU) : (accepted x).reg 19 = x.reg 19 := by
    exact (clear_keeps _ _ (by decide)).trans
      (congrArg (fun gprs => (CPU.mk 0 gprs x.mem).reg 19) (reject_effect x).2.1)
  have pointers : (accepted u).reg 19 = (accepted v).reg 19 := by
    rw [keep,keep,left.savedSignature,right.savedSignature,shared.signature]
  have flow : PublicFlow [0,19] (accepted u) (accepted v) := by
    refine ⟨clearPC,?_⟩
    intro r seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · rw [reg_zero,reg_zero]
    · exact pointers
  have loading : observations (loadWords 19 0) (accepted u) = observations (loadWords 19 0) (accepted v) :=
    fragment_trace flow (by decide +kernel)
  unfold rPrefixTrace
  rw [loading]
  change ([[Access.fetch u.pc 4]] ++ [[Access.fetch (reject.step u).pc 2]]) ++ _ =
    ([[Access.fetch v.pc 4]] ++ [[Access.fetch (reject.step v).pc 2]]) ++ _
  rw [pc,nextPC]

theorem zero_gate_public (delta : Crypto.RISCV64.Addr) {s t : CPU} (pc : s.pc = t.pc) :
    observations (joinWords ++ [rejectZero delta]) s =
      observations (joinWords ++ [rejectZero delta]) t := by
  have flow : PublicFlow [0] s t := by
    refine ⟨pc,?_⟩
    intro r seen
    have eq : r = 0 := by simpa using seen
    rw [eq,reg_zero,reg_zero]
  exact terminal_trace flow (by decide +kernel) (fun _ => rfl)

end Discv5.Imported.Secp256k1Verify.RISCV64
