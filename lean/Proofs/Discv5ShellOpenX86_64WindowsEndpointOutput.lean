import Proofs.Discv5ShellOpenX86_64WindowsEndpointEntry
import Proofs.Discv5ShellOpenX86_64WindowsNameBytes

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ENREndpoint (Endpoint)
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.ShellEndpoint.X86_64 (readEndpoint)

def withEndpoint (ep : UDPEndpoint) (value : Endpoint) : Surface
  | .port => value.port
  | .family => value.family
  | .low => value.low
  | .high => value.high
  | i => started ep i

def endpointRegion (s : Cpu) : Region := ⟨s.regs.rdx + 24, 32⟩

theorem endpointInside (e : Entry g ep s) {p : Val} (hit : (endpointRegion s).Contains p) :
    (eventRegion s).Contains p := (shifted_output (e.regionsValid _ (by simp))).2 p hit

theorem beforeEndpoint (e : Entry g ep s) (i : Cell) (early : i.offset < 24)
    {j : Nat} (hj : j < 8) :
    ¬(endpointRegion s).Contains
        (i.addr s + BitVec.ofNat 64 j) := by
  intro inside
  by_cases ctx : i.inContext
  · have here := i.within e hj
    rw [Cell.region, if_pos ctx] at here
    exact e.eventApart _ here (endpointInside e inside)
  · have endOff : i.offset + 8 ≤ 24 := by cases i <;> first | exact of_decide_eq_true rfl | contradiction
    have lower := inside.1
    rw [Cell.addr, Cell.region, if_neg ctx, BitVec.add_assoc, ← BitVec.ofNat_add] at lower
    change ((eventRegion s).base + 24#64).toNat ≤
      ((eventRegion s).base + BitVec.ofNat 64 (i.offset + j)).toNat at lower
    have valid : (eventRegion s).base.toNat + 56 ≤ 2^64 :=
      e.regionsValid (eventRegion s) (by simp)
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at lower
    change ((eventRegion s).base.toNat + 24) % 2^64 ≤ _ at lower
    rw [Nat.mod_eq_of_lt (by omega : (eventRegion s).base.toNat + 24 < 2^64)] at lower
    have := Nat.mod_le ((eventRegion s).base.toNat + (i.offset + j) % 2^64) (2^64)
    have := Nat.mod_le (i.offset + j) (2^64)
    omega

theorem endpointOutput (e : Entry g ep s) (orig : inspect s t = started ep)
    (memory : ∀ a, ¬(endpointRegion s).Contains a → u.mem.read a = t.mem.read a)
    {value : Endpoint} (payload : readEndpoint u.mem (s.regs.rdx + 24) = value) :
    inspect s u = withEndpoint ep value := by
  have same (i : Cell) (h : i.offset < 24) : inspect s u i = started ep i := by
    rw [← orig]
    apply read_word_unchanged
    exact fun _ fit => memory _ (beforeEndpoint e i h fit)
  funext i
  cases i
  · exact same .fd (by decide)
  · exact same .life (by decide)
  · exact same .tag (by decide)
  · exact same .size (by decide)
  · exact same .kind (by decide)
  · exact same .error (by decide)
  · exact congrArg Endpoint.port payload
  · have part := congrArg Endpoint.family payload
    change u.mem.readSize .q (s.regs.rdx + 24 + 8#64) = _ at part
    rw [BitVec.add_assoc] at part
    exact part
  · have part := congrArg Endpoint.low payload
    change u.mem.readSize .q (s.regs.rdx + 24 + 16#64) = _ at part
    rw [BitVec.add_assoc] at part
    exact part
  · have part := congrArg Endpoint.high payload
    change u.mem.readSize .q (s.regs.rdx + 24 + 24#64) = _ at part
    rw [BitVec.add_assoc] at part
    exact part


theorem endpointWork (e : Entry g ep s) (p : Working s t (started ep))
    {value : Endpoint} (live : u.ms = none) (sp : u.regs.rsp = localBase s)
    (src : u.regs.rbx = t.regs.rbx) (ctx : u.regs.rbp = t.regs.rbp) (evt : u.regs.r12 = t.regs.r12)
    (memory : ∀ a, ¬(endpointRegion s).Contains a → u.mem.read a = t.mem.read a)
    (payload : readEndpoint u.mem (s.regs.rdx + 24) = value) : Working s u (withEndpoint ep value) := by
  have localMem : LocalFrame s t.mem u.mem := fun a away =>
    memory a (fun h => away (.inr (.inr (endpointInside e h))))
  refine ⟨live, sp, src.trans p.input, ctx.trans p.ctx, evt.trans p.event,
    LocalFrame.weak p.frame localMem, p.saved.preserve e localMem, ?_, endpointOutput e p.output memory payload⟩
  intro i lo hi
  exact (memory _ (fun h => e.eventApart _ (offset_in (e.regionsValid (context s) (by simp)) hi)
    (endpointInside e h))).trans (p.tail i lo hi)

end Discv5.ShellOpen.X86_64.Windows
