import ImportedProofs.Secp256k1Verify.X86_64.PublicStores

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

private theorem read_s_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (sig : s.regs.get .r14 = t.regs.get .r14)
    (liveS : s.ms = none) (liveT : t.ms = none) : sPrefixTrace s = sPrefixTrace t := by
  have a : StoredScalar 0x220#64 s (storedR s) := store_scalar_effect s _ liveS
  have b : StoredScalar 0x220#64 t (storedR t) := store_scalar_effect t _ liveT
  have advance : (storedR s).rip = (storedR t).rip := by rw [a.pc,b.pc,pc]
  have pointer : (storedR s).regs.get .r14 = (storedR t).regs.get .r14 := by rw [a.registers,b.registers,sig]
  unfold sPrefixTrace
  rw [store_scalar_public 0x220#64 pc sp liveS liveT,
    read_be_public .r14 32 4 (by decide) (by decide) (by decide) advance pointer (a.live.trans liveS) (b.live.trans liveT)]

private theorem half_pointer_public {s t : Cpu} (pc : s.rip = t.rip) :
    parentTrace [halfOrderAddress] s = parentTrace [halfOrderAddress] t := by
  change [(s.rip,halfOrderAddress,[])] = [(t.rip,halfOrderAddress,[])]
  rw [pc]

private theorem word_trace (carried : Bool) (reg : GPR) (off : Val) (u : Cpu) (live : u.ms = none) :
    parentTrace (compareSWord carried reg off) u =
      [(u.rip,loadWord .rax .rdx off (if carried then 4 else 3),[⟨false,u.regs.get .rdx + off,8⟩]),
        (u.rip + (if carried then 4 else 3),
          ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.reg reg),3⟩,[])] := by
  have access (w : Nat) :
      (Image.parent.observes u (loadWord .rax .rdx off w)).getD [] =
        [⟨false,u.regs.get .rdx + off,8⟩] := by
    simp [loadWord,fromReg,Image.observes,Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]
  have pc (w : Nat) : (step (loadWord .rax .rdx off w) u).rip = u.rip + BitVec.ofNat 64 w := by
    rw [load_word_effect _ _ _ _ _ live]
  have arith (x : Cpu) :
      (Image.parent.observes x ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.reg reg),3⟩).getD [] = [] := by
    cases carried <;> rfl
  simp only [compareSWord,parentTrace,pc,access,arith]
  cases carried <;> rfl


private theorem compare_words_public (ops : List (Bool × GPR × Val)) {s t : Cpu}
    (valid : ∀ k ∈ ops, GPR.rax ≠ k.2.1)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rdx = t.regs.get .rdx)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (ops.flatMap fun (c,r,k) => compareSWord c r k) s =
      parentTrace (ops.flatMap fun (c,r,k) => compareSWord c r k) t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨c,r,k⟩
    have reg := valid (c,r,k) List.mem_cons_self
    have a := word_compare c r k s liveS reg
    have b := word_compare c r k t liveT reg
    simp only [List.flatMap_cons, trace_append]
    rw [word_trace c r k s liveS,word_trace c r k t liveT,pc,ptr,
      ih (fun i hit => valid i (List.mem_cons_of_mem _ hit))
        (a.pc.trans ((congrArg (· + (if c then 7 else 6)) pc).trans b.pc.symm))
        ((a.saved .rdx (by decide)).trans (ptr.trans (b.saved .rdx (by decide)).symm))
        a.live b.live]

private theorem half_compare_public {s t : Cpu} (pc : s.rip = t.rip) (ptr : s.regs.get .rdx = t.regs.get .rdx)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace sBoundGate s = parentTrace sBoundGate t := by
  let ops : List (Bool × GPR × Val) := [(false,.r8,0),(true,.r9,8),(true,.r10,16),(true,.r11,24)]
  have valid : ∀ k ∈ ops, GPR.rax ≠ k.2.1 := by
    intro k hit
    simp only [ops,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> decide
  have trace := compare_words_public ops valid pc ptr liveS liveT
  have sameCode : (ops.flatMap fun (c,r,k) => compareSWord c r k) = compareSBound := by decide +kernel
  rw [sameCode] at trace
  have a := compare_half_effect s liveS
  have b := compare_half_effect t liveT
  have pcNext : (execute compareSBound s).rip = (execute compareSBound t).rip := by rw [a.pc,b.pc,pc]
  rw [sBoundGate,trace_append,trace_append,trace]
  change _ ++ [((execute compareSBound s).rip,branchCarry true 0x354#64,[])] =
    _ ++ [((execute compareSBound t).rip,branchCarry true 0x354#64,[])]
  rw [pcNext]

theorem SamePublic.s_gate {s t l m u v : Cpu} (same : SamePublic s t)
    (a : RTest s l u) (b : RTest t m v) {x y : List Event}
    (first : SObserved s u x) (second : SObserved t v y) : x = y := by
  have pc : u.rip = v.rip := by rw [a.pc,b.pc,same.pc,same.signatureR]
  have sp : u.regs.get .rsp = v.regs.get .rsp := by rw [a.stack,b.stack,same.sp]
  have sig : u.regs.get .r14 = v.regs.get .r14 := by rw [a.signature,b.signature,same.signature]
  have main (left : (loadedS u).rip = s.rip + 0xc5#64) (right : (loadedS v).rip = t.rip + 0xc5#64)
      (liveL : (loadedS u).ms = none) (liveR : (loadedS v).ms = none) : sLead u = sLead v := by
    have endPC := left.trans ((congrArg (· + 0xc5#64) same.pc).trans right.symm)
    exact congrArg₂ List.append (read_s_public pc sp sig a.live b.live) (zero_gate_public 0x37c#64 endPC liveL liveR)
  cases first with
  | zero zl pl ll =>
    cases second with
    | zero zr pr lr => exact main pl pr ll lr
    | nonzero nr => exact False.elim (nr (same.signatureS.symm.trans zl))
  | nonzero nl pl ll lnext _ lpc lptr alive =>
    cases second with
    | zero zr => exact False.elim (nl (same.signatureS.trans zr))
    | nonzero nr pr lr rnext _ rpc rptr blive =>
      rw [main pl pr ll lr, half_pointer_public (lnext.trans ((congrArg (· + 0xd7#64) same.pc).trans rnext.symm)),
        half_compare_public (lpc.trans ((congrArg (· + 0xde#64) same.pc).trans rpc.symm))
          (lptr.trans ((congrArg (· + 0x1978#64) same.pc).trans rptr.symm)) alive blive]

end Discv5.Imported.Secp256k1Verify.X86_64
