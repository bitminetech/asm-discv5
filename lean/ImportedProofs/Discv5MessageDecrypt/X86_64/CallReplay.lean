import ImportedProofs.Discv5MessageDecrypt.X86_64.PrepareReplay

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)

theorem native_child_call {base target : Val} {wc wg word : UInt32} {a : Authority}
    {s : Cpu} {site : Nat} (authority : CodeAuthority (chunks wc wg) base a)
    (resident : Crypto.X86_64.FieldReplay.loaded (chunks wc wg) base s)
    (linked : (site, callInstruction word) ∈ linkedSites wc wg)
    (siteFit : site + 5 ≤ extent) (atCall : s.rip = base + BitVec.ofNat 64 site)
    (live : s.ms = none) (canonicalDestination : canonical target = true)
    (relative : callDisplacement word = target - (base + BitVec.ofNat 64 site + 5#64))
    (writable : DataGrants a [⟨true, s.regs.rsp - 8#64, 8⟩]) :
    LinkedReplay (wrapperFamily base wc wg) a s
      [(s.rip, callInstruction word, [⟨true, s.regs.rsp - 8#64, 8⟩])] (enterChild s target) := by
  have stepCert : WrapperStep base wc wg a s site (callInstruction word)
      [⟨true, s.regs.rsp - 8#64, 8⟩] :=
    wrapper_step authority linked atCall live siteFit (.call (callDisplacement word) rfl) rfl writable
  have run := stepCert.replay resident
  have hits : s.rip + 5#64 + callDisplacement word = target := by
    rw [relative, atCall, BitVec.add_comm, BitVec.sub_add_cancel]
  have child : step (callInstruction word) s = enterChild s target := by
    unfold callInstruction
    rw [step_call_rel (len := 5) _ live (hits.symm ▸ canonicalDestination)]
    unfold enterChild
    rw [hits]
  exact child ▸ run

theorem call_return_slot_grants {a : Authority} {initial prepared : Cpu}
    (stack : Crypto.AES128GCMAE.X86_64.WriteRegion a (wrapperStack initial))
    (sp : prepared.regs.get .rsp = privateStack initial) :
    DataGrants a [⟨true, prepared.regs.rsp - 8#64, 8⟩] := by
  have address : prepared.regs.rsp - 8#64 = (wrapperStack initial).base + 1536#64 := by
    change prepared.regs.get .rsp - 8#64 = _
    rw [sp]
    change initial.regs.rsp - 1368#64 - 8#64 = initial.regs.rsp - 2912#64 + 1536#64
    bv_omega
  rw [address]
  exact write_data stack 1536 8 (show 1544 ≤ 2912 by decide)

theorem copy_call_delta {base copy gcm : Val} {wc wg : UInt32}
    (relocation : CallRelocation base copy gcm wc wg) :
    callDisplacement wc = copy - (base + 102#64 + 5#64) := by
  have decoded := (decode_linked_calls wc wg).1
  rw [relocation.copyTarget] at decoded
  have inst := Option.some.inj decoded
  have op := congrArg Instr.op inst
  injection op with t
  injection t with d
  simpa [BitVec.add_assoc] using d.symm

theorem gcm_call_delta {base copy gcm : Val} {wc wg : UInt32}
    (relocation : CallRelocation base copy gcm wc wg) :
    callDisplacement wg = gcm - (base + 127#64 + 5#64) := by
  have decoded := (decode_linked_calls wc wg).2
  rw [relocation.gcmTarget] at decoded
  have inst := Option.some.inj decoded
  have op := congrArg Instr.op inst
  injection op with t
  injection t with d
  simpa [BitVec.add_assoc] using d.symm

end Discv5.MessageDecrypt.X86_64
