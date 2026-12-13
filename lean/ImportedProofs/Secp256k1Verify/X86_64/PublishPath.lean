import ImportedProofs.Secp256k1Verify.X86_64.RZeroPath

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.P256.ModPow.X86_64 (checked_access read_word_of_agreement Readable)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset store64_outside)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64 (savedReg read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def publishTrace (u : Cpu) := parentTrace publish u ++ parentTrace leave (execute publish u)
def finished (u : Cpu) : Cpu := execute leave (execute publish u)

structure Finished (s u out : Cpu) : Prop where
  pc : out.rip = returnPC s
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  resultWord : out.mem.readSize .q (s.regs.get .rcx) = u.regs.get .rbp
  memory : ∀ p, ¬ (output s).Contains p → out.mem.read p = u.mem.read p
  live : out.ms = none

theorem Entry.publish_and_leave {s u : Cpu} {a : Authority} (h : Entry s a)
    (pc : u.rip = s.rip + 0x453#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (out : u.regs.get .rbx = s.regs.get .rcx)
    (linkWord : u.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, u.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i))
    (text : loaded instructions s.rip u) :
    LinkedReplay (family s.rip) a u (publishTrace u) (finished u) ∧ Finished s u (finished u) := by
  let v := execute publish u
  have pub := publish_effect u live
  have pc' : v.rip = s.rip + 0x45b#64 := by rw [pub.pc, pc, BitVec.add_assoc]; rfl
  have sp' : v.regs.get .rsp = s.regs.get .rsp - 888#64 := by
    rw [pub.registers, Regs.get_set_ne _ _ _ _ (by decide), sp]
  have unchanged (p : Val) (outside : ¬ (output s).Contains p) : v.mem.read p = u.mem.read p := by
    rw [pub.memory, out]
    have dist := caller_outside_delta (output s) h.outputWrite.extent p outside
    exact store64_outside _ _ _ _ dist
  have returnLink := read_word_of_agreement u.mem v.mem (link s) h.linkRead.extent
    (fun p hit => unchanged p (fun changed => h.outputLink p ⟨changed, hit⟩))
    0 (by change 0 + 8 ≤ 8; decide)
  have link' : v.mem.readSize .q (s.regs.get .rsp) = returnPC s := by
    simpa [link, linkWord] using returnLink
  let saveR := saveRegion s
  have saveRead : Readable saveR a :=
    Readable.slice h.stackRead 1760 48 (by decide : 1760 + 48 ≤ 1808)
  have saved' (i : Fin 6) :
      v.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = s.regs.get (savedReg i) := by
    have agree := read_word_of_agreement u.mem v.mem saveR saveRead.extent
      (fun p hit => unchanged p (fun changed => h.stackOutput p
        ⟨regionSlice_inside _ 1760 48 h.stackRead.extent (by change _ ≤ 1808; decide) p hit, changed⟩))
      (savedOffset i) (by change savedOffset i + 8 ≤ 48; fin_cases i <;> decide)
    rw [show saveR.base = savedBase s from save_base s, saved i] at agree
    exact agree
  have finish := leave_effect s v pub.live h.canonicalLink sp' link' saved'
  have permission : ∀ p, Crypto.X86_64.DataByte ⟨true, u.regs.get .rbx, 8⟩ p →
      canonical p = true ∧ a.writable p := by
    intro p hit
    rw [out] at hit
    exact checked_access true h.outputWrite.extent h.outputWrite.write 0 8 (by change 0 + 8 ≤ 8; decide) p (by simpa using hit)
  have pubData : DataGrants a publish u :=
    ⟨⟨[⟨true, u.regs.get .rbx, 8⟩], by
        simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
          Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset], by simpa using permission⟩, ⟨[], rfl, by simp⟩, trivial⟩
  let code := h.executable .verify
  have pRun := path_replay publish_site pc text ⟨code.code, code.separate⟩ pubData pub.live
  have qRun := leave_replay pc' (pRun.keeps_code code text) ⟨code.code, code.separate⟩
    (h.leave_data sp' pub.live) finish.live
  refine ⟨pRun.append qRun, ⟨finish.pc, finish.stack, finish.registers, ?_, ?_, ?_, finish.live⟩⟩
  all_goals unfold finished
  · rw [finish.status, pub.registers, Regs.get_set_same]
    rfl
  · rw [finish.memory, pub.memory, out, read64_write64]
  · intro p disjoint
    rw [finish.memory]
    exact unchanged p disjoint

end Discv5.Imported.Secp256k1Verify.X86_64
