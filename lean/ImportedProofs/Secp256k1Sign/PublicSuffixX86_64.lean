import ImportedProofs.Secp256k1Sign.PublicDigestX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.IDVerify.X86_64.CallerABI (returnPC leave)
open Discv5.IDVerify.X86_64 (digestSetup)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)

theorem issue_public {s t : Cpu} {layout : LinkLayout} {base : Val}
    (pc : s.rip = base + 123#64) (pc' : t.rip = base + 123#64)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    issueTrace layout s = issueTrace layout t := by
  have x := setup_pc pc ls
  have y := setup_pc pc' lt
  have ordered : parentTrace setup s = parentTrace setup t := by
    have form : setup.all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
    rw [parent_events form, parent_events form]
    apply plain_public (pc.trans pc'.symm) x.2.1 y.2.1
    simp only [setup, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl | rfl) <;> exact ⟨rfl,rfl,fun _ => rfl⟩
  simp only [issueTrace,ordered,x.1,y.1,x.2.2,y.2.2,sp]

theorem status_public {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) (result : s.regs.get .rax = t.regs.get .rax) :
    statusTrace s = statusTrace t := by
  have testPC : (step checkStatus s).rip = (step checkStatus t).rip := by
    rw [checkStatus,step_cmp_reg_imm .q .rax 4 ls,step_cmp_reg_imm .q .rax 4 lt]
    exact congrArg (· + 4#64) pc
  have branchTrace : parentTrace statusBranch s = parentTrace statusBranch t := by
    change [(s.rip, checkStatus, []), ((step checkStatus s).rip, skipInvalid, [])] =
      [(t.rip, checkStatus, []), ((step checkStatus t).rip, skipInvalid, [])]
    rw [pc,testPC]
  simp only [statusTrace,branchTrace,result]
  by_cases bad : t.regs.get .rax = 4#64
  · simp only [if_pos bad,List.append_cancel_left_eq]
    change [((execute statusBranch s).rip,invalid,[])] = [((execute statusBranch t).rip,invalid,[])]
    rw [status_fallthrough s ls (result.trans bad),status_fallthrough t lt bad]
    exact congrArg (fun q => [(q + 6#64,invalid,[])]) pc
  · simp only [if_neg bad]

theorem exit_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) (result : s.regs.get .rax = t.regs.get .rax)
    (ok : canonical (s.rip + 11#64) = true) :
    exitTrace s = exitTrace t := by
  rw [exitTrace,exitTrace,status_public pc ls lt result,status_effect s ls ok,
    status_effect t lt (pc ▸ ok)]
  apply congrArg (List.append _)
  apply leave_public
  · exact congrArg (· + 11#64) pc
  · simp only [Regs.get_set_ne _ .rax .rsp _ (by decide),sp]
  · exact ls
  · exact lt

theorem exit_bound (s : Cpu) : (exitTrace s).length ≤ 11 := by
  unfold exitTrace statusTrace
  by_cases bad : s.regs.get .rax = 4#64
  · simp only [if_pos bad, List.length_append, parent_trace_length]
    decide +kernel
  · simp only [if_neg bad, List.append_nil, List.length_append, parent_trace_length]
    decide +kernel

end Discv5.IDSign.X86_64
