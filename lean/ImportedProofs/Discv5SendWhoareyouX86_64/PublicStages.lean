import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughMask

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice)
open private wrapperEvents wrapper_trace_public from Proofs.AES128CTR.X86WrapperBaseline

structure PublicArguments (s t : Cpu) : Prop where
  stack : s.regs.rsp = t.regs.rsp
  context : s.regs.rdi = t.regs.rdi
  challenge : s.regs.rsi = t.regs.rsi

theorem CopyStage.public_events {p : Program} {s t l r : Cpu} {scope scope' : BorrowScope}
    {env : Environment scope} {env' : Environment scope'} {tick tick' : Nat} {branch : Callee}
    (a : CopyStage p scope env tick branch l) (b : CopyStage p scope' env' tick' branch r)
    (same : PublicArguments s t) (left : CopyLayout s (called l p.copy) branch)
    (right : CopyLayout t (called r p.copy) branch) :
    a.observations = b.observations := by
  have src : copySource s branch = copySource t branch := by
    cases branch <;> simp [copySource, challengeRegion, scratchRegion, same.challenge, same.context]
  have dst : copyTarget s branch = copyTarget t branch := by
    cases branch <;> simp [copyTarget, scratchRegion, same.context]
  have sources := left.src.trans ((congrArg discv5Region src).trans right.src.symm)
  have targets := left.dst.trans ((congrArg discv5Region dst).trans right.dst.symm)
  have size : (called l p.copy).regs.rdx = (called r p.copy).regs.rdx :=
    BitVec.eq_of_toNat_eq (congrArg Discv5.Baseline.Region.size targets)
  obtain ⟨_, first, finished⟩ := a.certified
  obtain ⟨_, second, finished'⟩ := b.certified
  exact (_root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ first second
    ⟨rfl, congrArg Discv5.Baseline.Region.base targets, congrArg Discv5.Baseline.Region.base sources, size,
      left.stack.trans (same.stack ▸ right.stack.symm), a.continuation.trans b.continuation.symm⟩
    finished finished').1

theorem MaskInput.capacity_public {p : Val} {call : WrapperInvocation p} {c : Challenge}
    (known : MaskInput call c) : wrapperOutputCapacity call.cpu = 72#64 :=
  BitVec.eq_of_toNat_eq known.capacity

theorem MaskInput.count_public {p : Val} {call : WrapperInvocation p} {c : Challenge}
    (known : MaskInput call c) : wrapperInputCount call.cpu = 47#64 := by
  have count := call.inputEncoding.count
  rw [known.input] at count
  rw [← byteView_read64] at count
  change wrapperInputCount call.cpu = _ at count
  simpa only [header_count] using count

theorem MaskInput.offset_public {p : Val} {call : WrapperInvocation p} {c : Challenge}
    (known : MaskInput call c) : call.cpu.mem.readSize .q (call.cpu.regs.get .rdx + 8#64) = 24#64 := by
  have offset := call.inputEncoding.offset
  rw [known.input] at offset
  rw [← byteView_read64] at offset
  exact offset

theorem MaskLayout.public {p : Val} {s t : Cpu} {a b : WrapperInvocation p} {c d : Challenge}
    (same : PublicArguments s t) (l : MaskLayout s a.cpu) (r : MaskLayout t b.cpu)
    (input : MaskInput a c) (input' : MaskInput b d) :
    WrapperPublic a.cpu b.cpu := by
  refine ⟨⟨a.pc.trans b.pc.symm, ?_⟩, input.capacity_public.trans input'.capacity_public.symm,
    input.count_public.trans input'.count_public.symm, input.offset_public.trans input'.offset_public.symm⟩
  intro reg accepted
  simp only [wrapperPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at accepted
  rcases accepted with rfl | rfl | rfl | rfl | rfl
  · rw [l.stack, r.stack, same.stack]
  · rw [l.key, r.key, same.challenge]
  · rw [l.counter, r.counter, same.challenge]
  · rw [l.input, r.input]
    simp [inputBuffer, scratchRegion, regionSlice, same.context]
  · rw [l.output, r.output]
    simp [maskBuffer, scratchRegion, regionSlice, same.context]

theorem ThroughMask.trace_exact {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {c : Challenge}
    (entry : Entry p a actual s c) (valid : (⟨p.ctr, literalsOffset⟩ : Region).Valid)
    {env : Environment (p.scope s actual)} {tick : Nat}
    (mask : ThroughMask p s (p.scope s actual) env tick c) :
    mask.trace = wrapperEvents mask.child := by
  obtain ⟨localEnv, _, _, native⟩ := mask.ctr
  obtain ⟨out, path, _, result, _⟩ := wrapper_scheduled mask.child localEnv
  have outside (r : CtrRoutine) (i : Nat) (inside : i < Crypto.Keccak256.byteLength r.bytes) :
      Callee.ctr.resume p.base ≠ p.ctr + BitVec.ofNat 64 (r.offset + i) := by
    intro same
    apply entry.childReturnOutside .ctr
    rw [same]
    have bound := ctr_routine_bound r
    have reached := caller_region_contains_offset _ valid (r.offset + i) (by change r.offset + i < literalsOffset; omega)
    change p.ctr.toNat ≤ _ ∧ (p.ctr + BitVec.ofNat 64 (r.offset + i)).toNat < p.ctr.toNat + literalsOffset at reached
    change p.ctr.toNat ≤ _ ∧ (p.ctr + BitVec.ofNat 64 (r.offset + i)).toNat < p.ctr.toNat + (literalsOffset + literals.size)
    exact ⟨reached.1, reached.2.trans_le (by omega)⟩
  exact (CtrScheduledRun.unique_until outside native path mask.ret (result.returns.trans mask.continuation)).2

theorem ThroughMask.public_events {p : Program} {a a' : Authority} {actual : Nat} {s t : Cpu}
    {c d : Challenge} (left : Entry p a actual s c) (right : Entry p a' actual t d)
    (valid : (⟨p.ctr, literalsOffset⟩ : Region).Valid)
    {env : Environment (p.scope s actual)} {env' : Environment (p.scope t actual)} {tick tick' : Nat}
    (m : ThroughMask p s (p.scope s actual) env tick c)
    (n : ThroughMask p t (p.scope t actual) env' tick' d) (same : PublicArguments s t) :
    m.trace = n.trace := by
  rw [m.trace_exact left valid, n.trace_exact right valid]
  exact wrapper_trace_public m.child n.child (MaskLayout.public same m.layout n.layout m.input n.input)

end Discv5.SendWhoareyou.X86_64
