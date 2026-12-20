import ImportedProofs.Secp256k1Sign.RecordLocalCallsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

open Crypto.Poly1305.X86_64 (move_effect)
variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

theorem list_direction (s : Cpu) (kind : Envelope) (live : s.ms = none) :
    (execute (listArgs kind) s).flags.df = s.flags.df := by
  cases kind <;> simp only [listArgs,execute,List.foldl_cons,List.foldl_nil]
  · rw [step_lea .q .rdi _ live rfl,move_effect _ .rsi .rbp (by exact live),
      step_mov_reg_imm .d .rdx 192 (by exact live)]
  · rw [step_lea .q .r12 _ live rfl,move_effect _ .rdi .r12 (by exact live),
      step_lea .q .rsi _ (by exact live) rfl,step_mov_reg_imm .d .rdx 192 (by exact live)]

theorem body_direction (s : Cpu) (live : s.ms = none) :
    (execute bodyArgs s).flags.df = s.flags.df := by
  simp only [bodyArgs,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rax live,step_lea .q .rsi _ (by exact live) rfl,
    move_effect _ .rdx .rbp (by exact live)]

theorem ListRun.direction {h xs} (run : ListRun h l base state work kind x s t xs) :
    t.flags.df = false :=
  (congrArg (fun q : Cpu => q.flags.df) run.done.restored.2.2.2.symm).trans run.entry.directionClear

theorem BufferAccess.list_entry (buffer : BufferAccess a work) (slot : StackAccess a state work)
    (room : SignSpace state work 1992) (asset : HeaderAsset a l base work kind s.mem)
    (live : s.ms = none) (df : s.flags.df = false) (sp : s.regs.rsp = work) :
    HeaderWindow (headerAuth a) state work (listCall l base kind s) := by
  have args := list_args kind s live
  exact buffer.header slot room (args.memory.symm ▸ asset) args.live
    ((list_direction s kind live).trans df) (args.stack.trans sp)

theorem BufferAccess.body_entry (buffer : BufferAccess a work) (slot : StackAccess a state work)
    (room : SignSpace state work 1992) (asset : BodyAsset a l base work kind s.mem)
    (live : s.ms = none) (df : s.flags.df = false) (sp : s.regs.rsp = work) :
    CopyLoan (copyAuth a) (scratchInput work) (scratchOutput work) (bodyCall l base kind s) := by
  have args := body_args s live
  have sub (q : Val) (hit : (scratchOutput work).Contains q) : (⟨work,2112⟩ : Region).Contains q := by
    have fit := room.workValid
    simp only [scratchOutput,window,Region.Contains,offset_nat (by omega : work.toNat + 1408 < 2^64)] at hit ⊢
    omega
  refine copy_admission slot room (args.memory.symm ▸ asset) args.live
    ((body_direction s live).trans df) (args.stack.trans sp)
    (fun q hit h => slot.buffer q hit (sub q h)) ?_ (fun q hit => buffer.write _ (sub q hit))
  intro q hit
  apply buffer.read
  simp only [scratchInput,Region.Contains] at hit ⊢
  omega

theorem PayloadRun.enclose {history trace au ab}
    (run : PayloadRun au ab l x sk i s trace history)
    (fit : (payload x).length ≤ 233) (room : SignSpace (statePtr i) (workPtr i) 1992)
    (grant : SignGrant a (statePtr i) (workPtr i) addr i) (canon : canonical (workPtr i) = true)
    (header : HeaderAsset a l i.rip (workPtr i) .content i.mem)
    (body : BodyAsset a l i.rip (workPtr i) .content i.mem) :
    ∃ t u xs ys, Enclosed (headerAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i) x sk i s t u xs ys := by
  have measured := run.outcome.1
  have kept := run.storage room
  have slot := grant.slot room canon
  have window := grant.buffer_access.list_entry slot room (header.updated kept)
    measured.live measured.direction measured.stack
  apply measured.enclose fit room.toSpace (caller_slot room) window
  intro t xs first
  have step := kept.trans (widen_local (first.local_write fit) room (by intro;decide))
  exact grant.buffer_access.body_entry slot room (body.updated step)
    first.done.restored.2.2.1 first.direction first.stack

end Discv5.RecordBuild.X86_64
