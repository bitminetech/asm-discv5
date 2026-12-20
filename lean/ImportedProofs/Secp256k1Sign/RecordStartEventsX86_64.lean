import ImportedProofs.Secp256k1Sign.RecordRunFrameX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


open Crypto.HMACSHA256.X86_64 (saveSlots)
open Crypto.Kzg.FrMul.X86_64 (observe pushInstruction push_observe)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Crypto.ChaCha20.X86_64 (fromReg)

theorem reserve_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (callerEnter 2120#64 7) s = publicEvents (callerEnter 2120#64 7) t := by
  have pushes (slots : List (GPR × Nat)) (u : Cpu) :
      publicEvents (slots.map pushInstruction) u = observe (slots.map pushInstruction) u := by
    induction slots generalizing u with
    | nil => rfl
    | cons slot tail ih =>
      simp only [List.map_cons, publicEvents, observe, ih]
      rfl
  have afterPC (u : Cpu) (live : u.ms = none) :
      (execute (saveSlots.map pushInstruction) u).rip = u.rip + 10#64 := by
    change (X86.run (saveSlots.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)) u).rip = _
    rw [Crypto.HMACSHA256.X86_64.run_save_registers saveSlots u live]
    simp [saveSlots, Crypto.HMACSHA256.X86_64.saveRegister, BitVec.add_assoc]
  change publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2120), 7⟩]) s =
    publicEvents (saveSlots.map pushInstruction ++ [⟨.bin .sub .q (.reg .rsp) (.imm 2120), 7⟩]) t
  rw [publicEvents_append, publicEvents_append, pushes, pushes, push_observe saveSlots ls lt pc sp]
  change _ ++ [((execute (saveSlots.map pushInstruction) s).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 2120), 7⟩ : Instr), [])] =
    _ ++ [((execute (saveSlots.map pushInstruction) t).rip, (⟨.bin .sub .q (.reg .rsp) (.imm 2120), 7⟩ : Instr), [])]
  rw [afterPC s ls, afterPC t lt, pc]


def incoming (l : LinkLayout) (s : Cpu) := parentTrace (entry ++ [branch .sequence l]) s

theorem parent_append (ops tail : List Instr) (s : Cpu) :
    parentTrace (ops ++ tail) s = parentTrace ops s ++ parentTrace tail (execute ops s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append,parentTrace,ih];rfl

theorem arg_observations (s : Cpu) (live : s.ms = none) :
    parentTrace arguments s = [(s.rip,move .rbx .rdi,[]),(s.rip + 3,move .rdi .rsp,[]),
      (s.rip + 3 + 3,⟨.mov .q (.reg .rsi) (.mem (fromReg .rbx 104)),4⟩,[⟨false,s.regs.rdi + 104,8⟩])] := by
  rw [arguments,parentTrace,move_effect _ .rbx .rdi live,parentTrace,move_effect _ .rdi .rsp (by exact live)]
  change _ :: _ :: [(_,_,[(⟨false,s.regs.rdi + 0#64 + 104,8⟩ : Crypto.ARM64.Imported.DataAccess)])] = _
  rw [BitVec.add_zero]
  rfl

theorem incoming_view {l : LinkLayout} {s : Cpu} {a} (before : BeforeAssets a l s) :
    incoming l s = publicEvents (callerEnter 2120 7) s ++
      [(s.rip+17,move .rbx .rdi,[]),(s.rip+17+3,move .rdi .rsp,[]),
       (s.rip+17+3+3,⟨.mov .q (.reg .rsi) (.mem (fromReg .rbx 104)),4⟩,[⟨false,statePtr s + 104,8⟩]),
       (s.rip+27#64,branch .sequence l,[⟨true,workPtr s - 8,8⟩])] := by
  have form : (callerEnter 2120 7).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
  have loaded := entry_effect s before.running
  have last : parentTrace [branch .sequence l] (execute entry s) =
      [(s.rip+27#64,branch .sequence l,[⟨true,workPtr s - 8,8⟩])] := by
    rw [← loaded.pc,show workPtr s = (execute entry s).regs.rsp from loaded.stack.symm];rfl
  rw [incoming,parent_append,last,entry,parent_append,parent_events form,caller_enter_execution _ _ _ before.running,
    arg_observations _ ((entered_caller_state s 2120 7).1.trans before.running),List.append_assoc]
  have eq := entered_caller_state s 2120 7
  have rdi : (enteredCaller s 2120 7).regs.rdi = statePtr s := by
    change (enteredCaller s 2120 7).regs.get .rdi = _
    rw [eq.2.2.1,Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi)];rfl
  rw [eq.2.1,rdi];rfl

end Discv5.RecordBuild.X86_64
