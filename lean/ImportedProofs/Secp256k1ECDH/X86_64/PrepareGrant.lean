import ImportedProofs.Secp256k1ECDH.X86_64.Prepare

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append saveWord save_word_accesses save_word_effect execute_append)
open Crypto.P256.ModPow.X86_64 (checked_access)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Secp256k1PublicKey (validScalar)

private theorem store_grant {a : Authority} {s : Cpu} (src : GPR) (off : Val) (len : Nat)
    (write : DataPermitted a ⟨true, s.regs.get .rsp + off, 8⟩) :
    ∃ events, Crypto.Poly1305.X86_64.localAccesses s (saveWord .rsp off src len) = some events ∧
      ∀ x ∈ events, DataPermitted a x :=
  ⟨[_], save_word_accesses s .rsp off src len, fun _ hit => (List.mem_singleton.mp hit).symm ▸ write⟩
private theorem key_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (write : ∀ i, i + 8 ≤ 32 → DataPermitted a ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (192 + i), 8⟩) :
    DataGrants a keyStores s := by
  simp only [keyStores, DataGrants]
  refine ⟨store_grant .r8 192 8 (write 0 (by decide)), ?_⟩
  rw [save_word_effect s .rsp 192 .r8 8 live]
  refine ⟨store_grant .r9 200 8 (write 8 (by decide)), ?_⟩
  rw [save_word_effect _ .rsp 200 .r9 8 (by exact live)]
  refine ⟨store_grant .r10 208 8 (write 16 (by decide)), ?_⟩
  rw [save_word_effect _ .rsp 208 .r10 8 (by exact live)]
  exact ⟨store_grant .r11 216 8 (write 24 (by decide)), trivial⟩

theorem Entry.scalarStores {s t : Cpu} {a : Authority} (h : Entry s a) (state : Validated s t) :
    DataGrants a keyStores t := by
  apply key_grants state.active
  intro i fit
  rw [state.sp]
  have addr : (stack s).base + BitVec.ofNat 64 (1112 + i) =
      s.regs.get .rsp - 344#64 + BitVec.ofNat 64 (192 + i) := by
    unfold stack Crypto.HMACSHA256.stackRegion
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [← addr]
  exact checked_access true h.stackWrite.extent h.stackWrite.write _ 8 (by change 1112 + i + 8 ≤ 1264; omega)

theorem Entry.prepare {s t : Cpu} {a : Authority} {events : List Event}
    (h : Entry s a) (trace : ValidationTrace s a t events)
    (path : LinkedReplay (familyAt s.rip) a s events t)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    LinkedReplay (familyAt s.rip) a s (events ++ mulEvents t) (mulEntry t) ∧
      (mulEvents t).length = 8 ∧ MulCall s.rip t (mulEntry t) := by
  obtain ⟨pc, state⟩ := trace.accepted peer valid
  have code := h.executable .wrapper
  obtain ⟨run, facts⟩ := prepare_replay pc state.active (path.keeps_code code (h.code .wrapper)) code
    (h.near mulOffset (by decide)) (h.scalarStores state) (by
      rw [state.sp, BitVec.sub_sub]
      exact h.child_slot)
  exact ⟨path.append run, facts⟩

end Discv5.Imported.Secp256k1ECDH.X86_64
