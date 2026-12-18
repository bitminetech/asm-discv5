import ImportedProofs.Discv5HandleMessage.X86_64Foundation

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open OnPong.X86_64 (CopyMapping)
variable {q : Word} {id : ByteArray}

theorem Origin.codeFree (h : Origin auth l code d initial plaintext offset) (slot : WordSlot l q) :
    CodeFree initial q := by
  intro k hk hit
  exact h.free _ (h.image _ hit) (slot.inside.2 _
    (Crypto.ARM64.Imported.caller_region_contains_offset _ slot.inside.1 k hk))

def copyGrants (auth : MsgFinish.X86_64.Authority) : Copy.X86_64.Grants :=
  ⟨auth.executable,auth.readable,auth.writable⟩

theorem Station.slot (here : Station l code initial s) (h : Origin auth l code d initial plaintext offset) :
    (s.regs.rsp-8#64).toNat % 16 = 8 ∧
    (Crypto.Baseline.Region.mk (s.regs.rsp-8#64) 8).Valid ∧
    (∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j)) ∧
    (∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j)) ∧
    CodeFree initial (s.regs.rsp-8#64) := by
  rw [here.stack]
  exact ⟨h.aligned,h.validSlot,fun j hj hit => h.privateSlot j hj (.inr hit),
    fun j hj hit => h.privateSlot j hj (.inl hit),fun j hj hit => h.away j hj (h.image _ hit)⟩

theorem Origin.copySpace (h : Origin auth l code d initial plaintext offset)
    (rsp : t.regs.rsp = (stack initial).base-8#64) (fixed : fixedRegs t = fixedRegs initial)
    (mapping : CopyMapping (copyGrants auth) t code) :
    CopySpace (copyGrants auth) l code t := by
  simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at fixed
  refine ⟨h.free,fixed.2.2.2.2.2.trans h.direction,by rw [rsp]; exact h.aligned,?_,?_,mapping⟩
  · unfold Copy.X86_64.stack
    rw [rsp]
    exact h.validSlot
  · intro q hit
    unfold Copy.X86_64.stack at hit
    rw [rsp] at hit
    let a := (stack initial).base-8#64
    change a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + 8 at hit
    have top := q.isLt
    let k := q.toNat-a.toNat
    have lt : k < 8 := by unfold k; omega
    have eq : q = a + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
        Nat.mod_eq_of_lt (by unfold k; omega : a.toNat + k < 2^64)]
      unfold k
      omega
    rw [eq]
    exact fun inside => h.privateSlot k lt (.inr inside)

private theorem at_move (h : Origin auth l code d initial plaintext offset)
    {base : Address} {k : Site} (sp : s.regs.rsp = (stack initial).base)
    (fixed : fixedRegs s = fixedRegs initial)
    (mapping : CopyMapping (copyGrants auth) (moveCall base k s) code) :
    CopySpace (copyGrants auth) l code (moveCall base k s) :=
  h.copySpace (t := moveCall base k s) (congrArg (· - 8#64) sp) fixed mapping

def payloadCall (base : Address) (l : Layout) (s : Cpu)
    (body : ByteArray) (offset : Nat) (tag : UInt8) :=
  moveCall base 23 (fillState base (encodedArea l).base (beginState base (body.size+1) offset tag s))

theorem Station.payloadSpace (here : Station l code initial s) (h : Origin auth l code d initial plaintext offset)
    (arg : s.regs.rdi = l.scratch.base)
    (mapping : CopyMapping (copyGrants auth) (payloadCall initial.rip l s body offset tag) code) :
    CopySpace (copyGrants auth) l code (payloadCall initial.rip l s body offset tag) := by
  have regs := (body_frame_setup (s := s) (base := initial.rip) body offset tag h.valid h.free).2
  have args := begin_body (s := s) (l := l) initial.rip body.size offset tag arg
  have sp := (fill_keeps initial.rip args).2.2.trans (begin_stack initial.rip body.size offset tag s)
  exact at_move h (sp.trans here.stack) (regs.trans here.fixed) mapping

def identifierCall (base : Address) (l : Layout) (s : Cpu)
    (q : Word) (_id : ByteArray) :=
  moveCall base 51 (addressState base (OnPong.start (byteView s.mem) q) (blankState base l.scratch.base s))

private theorem address_regs (s : Cpu) (pc1 pc2 pc3 pc4 off dx dy : Address) :
    let u := movePC s .rdi (s.regs.r15 + dx) pc1
    let w := movePC u .rsi off pc2
    let z := movePC w .rsi (w.regs.r15 + w.regs.rsi + dy) pc3
    let t := movePC z .rdx z.regs.rbp pc4
    t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.rsp = s.regs.rsp :=
  ⟨rfl,rfl,rfl⟩

theorem Station.identifierSpace (here : Station l code initial s) (h : Origin auth l code d initial plaintext offset)
    (mapping : CopyMapping (copyGrants auth) (identifierCall initial.rip l s q id) code) :
    CopySpace (copyGrants auth) l code (identifierCall initial.rip l s q id) := by
  have regs := (id_frame_setup (s := s) (base := initial.rip) q h.valid h.free).2
  have sp := (address_regs (blankState initial.rip l.scratch.base s) (sitePC initial.rip 47)
    (sitePC initial.rip 48) (sitePC initial.rip 49) (sitePC initial.rip 50)
    (OnPong.start (byteView s.mem) q) 64 9408).2.2
  exact at_move h (sp.trans here.stack) (regs.trans here.fixed) mapping

end Discv5.HandleMessage.X86_64
