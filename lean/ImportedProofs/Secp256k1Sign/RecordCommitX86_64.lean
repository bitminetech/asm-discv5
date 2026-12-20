import ImportedProofs.Secp256k1Sign.RecordPublishArgsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move_effect)
open Discv5.Copy.X86_64 (Grants)

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

variable {s : Cpu} {state work base : Val} {bs : Bytes} {l : LinkLayout} {g : Grants}

theorem record_saved (live : s.ms = none) (target : canonical (s.rip + 44) = true) :
    (execute recordGuard s).regs.r12 = s.regs.r12 := by
  let q := execute (recordGuard.take 4) s
  have effect : q.rip = s.rip + 18 ∧ q.ms = none ∧ q.regs.r12 = s.regs.r12 := by
    simp only [q,recordGuard,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [step_sub_reg_reg .q .rax .r12 live,move_effect _ .rdx .rax (by exact live),
      step_mov_reg_imm .d .rax 4 (by exact live),step_cmp_reg_imm .q .rdx 300 (by exact live)]
    simp [BitVec.add_assoc,Regs.set,live]
  have dst : q.rip + BitVec.ofNat 64 2 + 24 = s.rip + 44 := by simp [effect.1,BitVec.add_assoc]
  change (step ⟨.jcc .a 24,2⟩ q).regs.r12 = _
  rw [step_jcc .a 24 effect.2.1 (fun _ => dst.symm ▸ target)]
  exact effect.2.2

theorem copy_kept {m n : Arm64.Memory} (keep : StateKept m n state) (toAddr : Val) (bytes : Bytes) :
    StateKept (m.writeBytes toAddr bytes) (n.writeBytes toAddr bytes) state := by
  induction bytes generalizing toAddr m n with
  | nil => exact keep
  | cons b rest ih =>
    rw [Arm64.Memory.writeBytes,Arm64.Memory.writeBytes]
    apply ih
    intro i hi
    by_cases atAddr : state + BitVec.ofNat 64 i = toAddr
    · subst toAddr
      simp [Arm64.Memory.write8,Arm64.Memory.rawPerm,keep i hi]
    · simp [Arm64.Memory.write8,atAddr,keep i hi]

def publishEntry (l : LinkLayout) (base : Val) (s : Cpu) :=
  enter .publish l base (execute publishArgs s)

theorem publish_run (live : s.ms = none) (space : Space state work)
    (room : ReturnSpace state work s.regs.rsp) (small : bs.length ≤ 300)
    (ptr : s.regs.rbx = state) (len : s.regs.rdx = BitVec.ofNat 64 bs.length)
    (record : s.regs.r12 = work + 1808)
    (buf : Buffer (byteView s.mem) (work + 1808) bs)
    (loan : CopyLoan g ⟨work,2112⟩ ⟨state,2096⟩ (publishEntry l base s)) :
    ∃ t events, Transfer g (publishEntry l base s) t bs events ∧
      StateKept (published (byteView s.mem) state bs) (byteView t.mem) state := by
  let u := publishEntry l base s
  let prior := (byteView s.mem).write64 (state+184) (BitVec.ofNat 64 bs.length)
  obtain ⟨_,_,stack,_,mem,dst,src,count⟩ := publish_args live
  have same (a : Val) (off : ∀ j < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView u.mem).cells a = prior.cells a := by
    change (byteView (((execute publishArgs s).mem).writeSize .q
      ((execute publishArgs s).regs.rsp - 8#64) _)).cells a = _
    unfold prior
    rw [mem,stack,ptr,len,← byteView_write64]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves off]
  have keep : StateKept prior (byteView u.mem) state := fun i hi => same _ (room.offState i hi)
  have before : Buffer (byteView u.mem) (work+1808) bs := by
    apply (space.stage_length small buf).keep
    intro i hi
    apply Crypto.ARM64.Imported.read8_of_cell
    rw [BitVec.add_assoc,show (1808 : Val) = BitVec.ofNat 64 1808 from rfl,← BitVec.ofNat_add]
    exact same _ (room.offWork _ (by omega))
  have size : u.regs.rdx.toNat = bs.length := by
    change (execute publishArgs s).regs.rdx.toNat = _
    rw [count,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have toAddr : u.regs.rdi = state+192 := dst.trans (by rw [ptr])
  obtain ⟨t,events,done⟩ := loan.invoke (space.publish_spans small) (src.trans record) toAddr size before
  refine ⟨t,events,done,?_⟩
  rw [done.writes,toAddr]
  exact copy_kept keep _ _

end Discv5.RecordBuild.X86_64
