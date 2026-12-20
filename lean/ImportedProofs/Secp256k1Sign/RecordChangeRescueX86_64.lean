import ImportedProofs.Secp256k1Sign.RecordChangeRestoreX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeTravelX86_64

namespace Discv5.RecordChange.X86_64.Recovery

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.Poly1305.X86_64 (move_effect)

structure Loan (g : Grants) (s : Cpu) : Prop where
  save : SaveGrant g s
  loaded : ImageLoaded (copyPC s) s.mem
  textOff : ∀ i < Copy.Image.x86_64.length,
    8 ≤ (copyPC s + BitVec.ofNat 64 i - (s.regs.rsp - 64)).toNat
  journalOff : ∀ i < 1544, 8 ≤ (tmpPtr s + BitVec.ofNat 64 i - (s.regs.rsp - 64)).toNat
  dataOnly : (copyText s).Disjoint (RecordChange.X86_64.input s)
  slot : (link s).Disjoint (RecordChange.X86_64.input s)
  canonicalBack : canonical (s.rip + 152) = true
  back : ¬(copyText s).Contains (s.rip + 152)
  resume : g.executable (s.rip + 152)
  source : ∀ a, (RecordChange.X86_64.loan s).Contains a → g.readable a
  destination : ∀ a, (RecordChange.X86_64.input s).Contains a → g.writable a

theorem Loan.grant {g : Grants} {s t : Cpu} {live : Address → Prop} (a : Loan g s)
    (frame : Retained live s.mem.read t.mem.read)
    (span : covers live (copyPC s) Copy.Image.x86_64.length)
    (active : t.ms = none) (df : t.flags.df = false)
    (ip : t.rip = s.rip + 132) (stack : t.regs.rsp = s.regs.rsp - 56)
    (state : root t = rootPtr s) (tmp : buffer t = tmpPtr s) :
    Grant g s.rip t := by
  have sp : t.regs.rsp - 8 = s.regs.rsp - 64 := by rw [stack,BitVec.sub_sub];rfl
  have output : dest t = RecordChange.X86_64.input s := by rw [dest,state];rfl
  have journal : origin t = RecordChange.X86_64.loan s := by rw [origin,tmp];rfl
  have stk : slotRegion t = link s := by rw [slotRegion,sp];rfl
  have code : ImageLoaded (target s.rip) (pushed s.rip t) := by
    have resident : Retained (fun q => ∃ i < Copy.Image.x86_64.length, q = copyPC s + BitVec.ofNat 64 i)
        s.mem.read (pushed s.rip t).read := by
      rintro _ ⟨i,hi,rfl⟩
      unfold pushed
      rw [sp,store64_outside _ _ _ _ (a.textOff i hi)]
      exact frame _ (span i hi)
    exact (text_bytes (r := copyText s) resident (fun i hi => ⟨i,hi,rfl⟩)).trans a.loaded
  refine ⟨ip,active,df,a.save.target,?_,?_,code,a.save.text,?_,?_,?_,?_,?_,?_,?_,
    a.canonicalBack,a.back,a.resume,a.save.codeGrant,?_,?_,?_⟩
  · rw [state,sp];exact fun i hi => (a.save.offState i hi).2
  · rw [tmp,sp];exact a.journalOff
  · rw [journal];exact a.save.dst
  · rw [output];exact a.save.src
  · rw [stk];exact a.save.slot
  · rw [journal,output];exact fun q h bad => a.save.buffers q bad h
  · rw [output];exact a.dataOnly
  · rw [stk,output];exact a.slot
  · rw [sp];exact a.save.aligned
  · rw [journal];exact a.source
  · rw [stk];exact a.save.stackGrant
  · rw [output];exact a.destination

end Discv5.RecordChange.X86_64.Recovery
