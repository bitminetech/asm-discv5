import ImportedProofs.Discv5ENRDecode.X86Gate
import ImportedProofs.Discv5ENRDecode.X86Call
import Equal.Discv5ZeroX86_64
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution execute_append move_effect)
open Discv5.Bucket.X86_64 (read_write_word)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem entry_forward (s : Cpu) (live : s.ms = none) :
    (execute entry s).flags.df = s.flags.df := by
  rw [entry, execute_append, caller_enter_execution _ _ _ live]
  let framed := enteredCaller s 56 4
  have running : framed.ms = none := live
  change (execute arguments framed).flags.df = s.flags.df
  simp only [arguments, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rbx .rdi running, move_effect _ .rbp .rsi (by exact running),
    move_effect _ .r12 .rdx (by exact running), step_mov_reg_imm .d .rax 1 (by exact running)]
  rfl

def clearSetup (t : Cpu) : Cpu :=
  {t with regs := (t.regs.set .rdi (t.regs.get .r12)).set .rsi 3208#64, rip := t.rip + 8#64}

theorem clear_setup_effect (t : Cpu) (live : t.ms = none) :
    execute Block.at42.ops t = clearSetup t := by
  change execute [Crypto.Poly1305.X86_64.move .rdi .r12, ⟨.mov .d (.reg .rsi) (.imm 3208), 5⟩] t = _
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .rdi .r12 live, step_mov_reg_imm .d .rsi 3208 (by exact live)]
  simp [clearSetup, Value.writeView, Value.trunc, BitVec.add_assoc]
  rfl

def clearCall (base : Val) (layout : LinkLayout) (s : Cpu) :=
  Edge.clear.enter layout base (clearSetup (checkedState s))

def clearPrefixTrace (layout : LinkLayout) (s : Cpu) :=
  let t := checkedState s
  let u := clearSetup t
  (checkedTrace s ++ parentTrace Block.at42.ops t) ++
    [(u.rip, Edge.clear.branch layout, [⟨true, u.regs.get .rsp - 8#64, 8⟩])]

def clearBase (base : Val) := base - 944#64

def callSlot (s : Cpu) := s.regs.get .rsp - 112#64

variable {base : Val} {layout : LinkLayout} {a : Authority} {s : Cpu}

theorem clear_link (base : Val) (layout : LinkLayout) (s : Cpu) :
    Discv5.Zero.X86_64.continuation (clearCall base layout s) = base + 55#64 := by
  simp only [Discv5.Zero.X86_64.continuation, clearCall, Edge.enter]
  exact read_write_word _ _ _

theorem EntryRights.clear_stack (h : EntryRights base layout a s) :
    (clearSetup (checkedState s)).regs.get .rsp - 8#64 = callSlot s := by
  have slot : (clearSetup (checkedState s)).regs.get .rsp = (checkedState s).regs.get .rsp := rfl
  rw [slot, h.frame.stack, callSlot, BitVec.sub_sub]
  rfl

theorem EntryRights.to_clear (h : EntryRights base layout a s)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat)
    (push : DataPermitted a ⟨true, callSlot s, 8⟩)
    (target : canonical (clearBase base) = true) :
    LinkedReplay (family base layout) a s (clearPrefixTrace layout s) (clearCall base layout s) := by
  have pc : (checkedState s).rip = base + 42#64 := by rw [h.branch, if_neg (by omega)]
  have image := h.check.keeps_code ⟨h.code.code, h.code.separate⟩ h.image
  have live := h.frame.live
  have data : DataGrants a Block.at42.ops (checkedState s) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have setup := Block.replay .at42 pc image h.code data (by rw [clear_setup_effect _ live]; exact live)
  rw [clear_setup_effect _ live] at setup
  have ready := h.check.append setup
  have pc' : (clearSetup (checkedState s)).rip = base + BitVec.ofNat 64 Edge.clear.offset := by
    change (checkedState s).rip + 8#64 = _
    rw [pc, BitVec.add_assoc]; rfl
  have dest : canonical (base + BitVec.ofInt 64 (Edge.clear.destinationOffset layout)) = true := by
    rw [clearBase, BitVec.sub_eq_add_neg] at target
    exact target
  exact ready.append (Edge.clear.replay pc' live
    (ready.keeps_code ⟨h.code.code, h.code.separate⟩ h.image) h.code
    (by rw [h.clear_stack]; exact push) dest)

end Discv5.ENRDecode.X86_64
