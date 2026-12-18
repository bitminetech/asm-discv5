import ImportedProofs.Discv5OnHandshake.X86_64Back
import ImportedProofs.Discv5OnHandshake.Cache
import Equal.Discv5SessionPutX86_64
import ImportedProofs.Discv5SendMessage.X86_64Find
import Proofs.Discv5DeriveKeysX86_64CopyRun

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Cpu}

structure PutArgs (l : Layout) (s : Cpu) : Prop where
  work : s.regs.rdi = l.scratch.base
  id : s.regs.rsi = l.scratch.base+176
  ep : s.regs.rdx = l.scratch.base+32
  write : s.regs.rcx = l.scratch.base+13080
  read : s.regs.r8 = l.scratch.base+13064

theorem put_args (call : AtChild base l q .put s) (work : q.work = l.scratch.base) :
    PutArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩

theorem put_table (args : PutArgs l s) (data : Cache l i (byteView s.mem)) :
    table s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
  unfold table context
  rw [args.work,byteView_read64]
  exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state

theorem put_slots (args : PutArgs l s) (data : Cache l i (byteView s.mem)) (j : Nat) :
    slotData s j = tableSlot (byteView s.mem) (l.slot j).base := by
  unfold slotData slotAddress
  rw [put_table args data,slot_address]
  dsimp only [tableSlot]
  rw [byteView_read64,BitVec.add_zero]
  rfl

theorem put_selected (args : PutArgs l s) (data : Cache l i (byteView s.mem)) :
    SessionPut.ExpectedX86_64.selectedAddress s = (chosenSlot l i).base := by
  have id : request s = field (byteView s.mem) (l.scratch.base+176) := by
    funext j
    unfold request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field (byteView s.mem) (l.scratch.base+32) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  unfold SessionPut.ExpectedX86_64.selectedAddress
  rw [funext (put_slots args data),id,ep,data.selection,put_table args data]
  exact slot_address l (selected i)

theorem put_payload (args : PutArgs l s) :
    SessionPut.ExpectedX86_64.expectedPayload s = toInstall l (byteView s.mem) := by
  unfold SessionPut.ExpectedX86_64.expectedPayload
  rw [args.work,args.id,args.ep,args.write,args.read,byteView_read64]
  rfl

private theorem written (m : Mem) (a : Word) (n : Nat) (value : Nat → Byte)
    (bytes : Copy.X86_64.readBytes m a n = (List.range n).map value)
    (j : Nat) (fit : j < n) : (byteView m).read8 (a+BitVec.ofNat 64 j) = value j := by
  have h := copy_octets m a n
  rw [bytes,octets,List.map_map] at h
  have same := List.map_inj_left.mp h j (List.mem_range.mpr fit)
  exact congrArg UInt8.toBitVec same

theorem put_bytes (args : PutArgs l s) (data : Cache l i (byteView s.mem))
    (keys : KeyBytes l i k (byteView s.mem))
    (effect : SessionPut.ExpectedX86_64.SlotEffect s t) :
    ∀ b < 112, (byteView t.mem).read8 ((chosenSlot l i).base + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (payload i k) b := by
  have bytes := effect.2
  rw [put_selected args data,put_payload args] at bytes
  intro b hb
  exact (written _ _ _ _ bytes b hb).trans (installed_byte data keys b)

end Discv5.OnHandshake.X86_64
