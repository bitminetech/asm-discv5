import ImportedProofs.Secp256k1Sign.RecordAfterRightsX86_64
import ImportedProofs.Secp256k1Sign.RecordContentTraceX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

open Crypto.Poly1305.X86_64 (execute_append caller_enter_execution enteredCaller entered_caller_state move_effect)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

def uintAuth (a : Authority) : RLPUInt.X86_64.Authority := ⟨a.readable,a.writable,a.executable⟩

structure BeforeAssets (a : Authority) (l : LinkLayout) (s : Cpu) : Prop where
  running : s.ms = none
  forward : s.flags.df = false
  returnOK : canonical (returnPC s) = true
  stack : canonical (workPtr s) = true
  apart : ∀ i < 2096, 56 ≤ (statePtr s + BitVec.ofNat 64 i - savedBase s).toNat
  stateRead : ∀ q, (⟨statePtr s,2096⟩ : Region).Contains q → a.readable q
  sequenceCode : ResidentCall a l s.rip (workPtr s) .sequence RLPUInt.X86_64.byteImage 86
    ⟨workPtr s,2112⟩ s.mem
  fieldCode : ∀ part : Part, ResidentCall a l s.rip (workPtr s) part.edge RLPBytes.X86_64.byteImage 109
    ⟨workPtr s,2112⟩ s.mem
  done : canonical (s.rip + 95) = true
  repeatAt : canonical (s.rip + 35) = true
  exit : canonical (s.rip + 327) = true
  header : HeaderAsset a l s.rip (workPtr s) .content s.mem
  body : BodyAsset a l s.rip (workPtr s) .content s.mem

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

theorem BeforeAssets.separate (g : BeforeAssets a l s) (q : Address) (saved : savedAt s q) :
    ¬Copy.ARM64.Within (statePtr s + 184) 308 q := by
  obtain ⟨i,hi,eq⟩ := saved
  rintro ⟨j,hj,atState⟩
  have h := g.apart (184+j) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
  change 56 ≤ (statePtr s + 184 + BitVec.ofNat 64 j - savedBase s).toNat at h
  rw [← atState,eq,show savedBase s + BitVec.ofNat 64 i - savedBase s = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem entry_direction (s : Cpu) (live : s.ms = none) :
    (execute entry s).flags.df = s.flags.df := by
  rw [entry,execute_append,caller_enter_execution _ _ _ live]
  have running : (enteredCaller s 2120 7).ms = none := (entered_caller_state s 2120 7).1.trans live
  simp only [arguments,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rbx .rdi running,move_effect _ .rdi .rsp (by exact running),
    step_mov_reg_mem .q .rsi (fromReg .rbx 104) (by exact running) rfl]
  rfl

theorem BeforeAssets.loop (g : BeforeAssets a l s)
    (room : SignSpace (statePtr s) (workPtr s) 1992) (grant : SignGrant a (statePtr s) (workPtr s) addr s) :
    LoopGrant (bytesAuth a) s.rip (statePtr s) (workPtr s) := by
  have stack := grant.slot room g.stack
  have key := g.fieldCode .key
  refine ⟨room.toSpace,caller_slot room,key.valid,stack.valid,key.separate,stack.buffer,?_,stack.aligned,
    g.stack,g.done,g.repeatAt,key.canonicalCode,key.fetch,grant.buffer_access.write,g.stateRead,stack.read,?_⟩
  · intro q hit slot
    exact key.apart q hit (.inl (room.slice_below (offset := 0) (len := 8) (by decide) q slot))
  · intro part
    have field := g.fieldCode part
    cases part <;> exact ⟨field.back,field.outside,field.resume⟩

theorem BeforeAssets.seed (g : BeforeAssets a l s) (started : Started l x sk s)
    (room : SignSpace (statePtr s) (workPtr s) 1992) (grant : SignGrant a (statePtr s) (workPtr s) addr s) :
    SeedGrant (uintAuth a) s.rip (statePtr s) (workPtr s) (sequenceCall l s) := by
  have touched := started.storage room
  have seqCode := g.sequenceCode.updated touched
  have key := (g.fieldCode .key).updated touched
  have slot := grant.slot room g.stack
  have sp : (sequenceCall l s).regs.rsp = workPtr s - 8#64 := by
    rw [started.reached.stack,workPtr,BitVec.sub_sub];rfl
  have slotEq : RLPUInt.X86_64.returnSlot (sequenceCall l s) = stackCell (workPtr s) :=
    congrArg (fun p => (⟨p,8⟩ : Region)) sp
  have back := started.reached.back
  refine ⟨room.toSpace,started.loaded.live,seqCode.loaded,seqCode.valid,slotEq.symm ▸ slot.valid,
    seqCode.separate,slotEq.symm ▸ slot.buffer,?_,(entry_direction s g.running).trans g.forward,
    g.stack,(fun j hj => seqCode.canonicalCode j (by omega)),?_,seqCode.fetch,grant.buffer_access.write,?_,?_,?_,
    key.valid,key.separate,key.loaded⟩
  · rw [sp];exact slot.aligned
  · rw [back];exact seqCode.back
  · rw [slotEq];exact slot.read
  · rw [back];exact seqCode.outside
  · rw [back];exact seqCode.resume

theorem BeforeAssets.payload (g : BeforeAssets a l s) (data : StateInput (byteView s.mem) (statePtr s) x sk)
    (room : SignSpace (statePtr s) (workPtr s) 1992)
    (grant : SignGrant a (statePtr s) (workPtr s) addr s) :
    ∃ out trace history, PayloadRun (uintAuth a) (bytesAuth a) l x sk s out trace history := by
  have target := g.sequenceCode.canonicalCode 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at target
  have link (i : Nat) (hi : i < 2096) :
      8 ≤ (statePtr s + BitVec.ofNat 64 i - (s.regs.rsp - 2176#64)).toNat := by
    by_contra! small
    apply (caller_slot room).offState i hi _ small
    rw [BitVec.ofNat_toNat,workPtr]
    bv_omega
  have opened := start_record l data g.running target (fun i hi => Nat.le_trans (by decide) (g.apart i hi)) link
  exact opened.run_payload (g.seed opened room grant) (g.loop room grant) g.exit

end Discv5.RecordBuild.X86_64
