import ImportedProofs.Discv5ENRDecode.X86ExpandPair
import ImportedProofs.Discv5ENRDecode.PointReference
import Proofs.Discv5IDVerifyX86CallerABI

namespace Discv5.ENRDecode.X86_64.Expand

open X86 Crypto.Secp256k1
open Crypto.X86_64 (Event platformState savedReg byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline (BorrowScope Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000

open Decompress.X86_64 (Invocation inputBuffer outputBuffer returnBuffer stackBuffer inputBytes)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

def linked (t : Cpu) : Region := ⟨t.rip,0x2498⟩

def scope (t : Cpu) : BorrowScope where
  shared q := (inputBuffer t).Contains q ∨ (linked t).Contains q ∨ (returnBuffer t).Contains q
  exclusive q := (stackBuffer t).Contains q ∨ (outputBuffer t).Contains q

structure Entry (t : Cpu) (a : Authority) : Prop where
  invocation : Invocation t.rip a t
  text : (linked t).Valid
  outside : ¬(linked t).Contains (returnPC t)

structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  call : Decompress.X86_64.SamePublic s t

abbrev maxSteps := Decompress.X86_64.stepBound

attribute [local irreducible] Decompress.X86_64.agrees Decompress.X86_64.inputBytes Decompress.reference
  Decompress.X86_64.stepBound

structure Published (s u : Cpu) : Prop where
  pc : u.rip = returnPC s
  sp : u.regs.get .rsp = s.regs.get .rsp + 8#64
  registers : ∀ i : Fin 6, u.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : u.ms = none
  platform : platformState u = platformState s
  value : Decompress.X86_64.agrees s (u.regs.get .rax) (byteView u.mem)

variable {s t u : Cpu} {a b : Authority} {events : List Event}

theorem Entry.before_return (h : Entry s a) (path : LinkedReplay (family s.rip) a t events u) :
    ∀ e ∈ events, e.1 ≠ returnPC s := by
  induction path with
  | nil => simp
  | @step x y r i accesses es live fetched form data allowed path ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · intro hit
      apply h.outside
      obtain ⟨j,lt,pc⟩ := Discv5.IDSign.X86_64.linked_fetch_pc fetched
      have bound := image_fits s.rip r
      change x.rip = _ at hit
      rw [← hit,pc,image_address,BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ h.text _ (by change _ < 0x2498; omega)
    · exact ih e later

private theorem complete_result {v : Cpu} (endState : Decompress.X86_64.Returned s t v)
    (value : Decompress.X86_64.agrees s (t.regs.get .rax) (byteView t.mem))
    (platform : platformState v = platformState s) : Published s v := by
  refine ⟨endState.pc,endState.stack,endState.restored,endState.live,platform,?_⟩
  exact Eq.mpr (congrArg₂ (Decompress.X86_64.agrees s) endState.status (congrArg byteView endState.memory)) value

theorem Entry.serial (h : Entry s a) :
    ∃ out events, LinkedReplay (family s.rip) a s events out ∧ Published s out ∧
      events.length ≤ maxSteps ∧ ∀ e ∈ events, e.1 ≠ returnPC s := by
  obtain ⟨u,ev,path,res,bound⟩ := h.invocation.full
  exact ⟨_,ev,path,complete_result res.after res.before.value path.keeps_platform,bound,h.before_return path⟩

theorem SamePublic.serial (same : SamePublic s t) (l : Entry s a) (r : Entry t b) :
    ∃ events u v, LinkedReplay (family s.rip) a s events u ∧ LinkedReplay (family t.rip) b t events v ∧
      u.rip = returnPC s ∧ v.rip = returnPC t := by
  have right := r.invocation
  rw [← same.pc] at right
  obtain ⟨u,v,events,x,y,p,q⟩ := Decompress.X86_64.paired_exit l.invocation right same.call
  rw [same.pc] at y
  exact ⟨events,u,v,x,y,p,q⟩

end Discv5.ENRDecode.X86_64.Expand
