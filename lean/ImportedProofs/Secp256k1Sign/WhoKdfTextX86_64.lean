import ImportedProofs.Secp256k1Sign.WhoKeyTextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

theorem Retains.copy {tr g} {dst : Crypto.Baseline.Region} (text : Retains W s u)
    (entry : Copy.X86_64.Entry g u) (run : Copy.X86_64.Completed u v tr)
    (ptr : u.regs.rdi = dst.base) (width : u.regs.rdx.toNat = dst.bytes)
    (valid : dst.Valid) (apart : ∀ q, W q → ¬dst.Contains q) :
    Retains W s v := by
  have moved := copy_effect entry run width
  rw [ptr] at moved
  apply text.next
  intro q hit
  apply moved.frame
  intro k hk eq
  apply apart q hit
  change q = dst.base + BitVec.ofNat 64 k at eq
  rw [eq]
  exact caller_region_contains_offset _ valid _ hk

theorem Retains.party {d tr g} (text : Retains W s u) (h : TextLoans W l s i)
    (space : Loan i j) (site : PartyCall l s i j d u)
    (entry : Copy.X86_64.Entry g u) (run : Copy.X86_64.Completed u v tr) :
    Retains W s v := by
  have dst := (Party.room space d).1
  exact text.copy (dst := d.dst i) entry run site.dst (by rw [site.len,Party.width];rfl)
    dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))

def KdfStates.visits (w : KdfStates) (l : LinkLayout) (t : Cpu) :=
  callVisits l .copyLocal t ++ callVisits l .copyRemote w.first ++ callVisits l .derive w.second ++
    [(.test .derived,w.out)]

attribute [local irreducible] Loaded Retains callVisits

theorem KdfPath.loaded {K w} (a : KdfPath l K s i idx pt t w)
    (h : TextLoans W l s i) (text : Retains W s t) (exit : canonical (s.rip + 593) = true) :
    Loaded W s (w.visits l t) ∧ Retains W s (derivedState l w.out) := by
  have start := a.copies.start
  have parties := a.copies.copies
  have space := loan start.valid start.matched
  obtain ⟨one,localCall⟩ := (plain_copy_local l).loaded start.pc start.active.stack start.active.live h text
  have first := localCall.party h space parties.first.call parties.first.entry parties.first.ran
  obtain ⟨two,remoteCall⟩ := (plain_copy_remote l).loaded parties.first.pc
    parties.first.next.stack parties.first.next.live h first
  have second := remoteCall.party h space parties.call parties.entry parties.ran
  obtain ⟨three,deriveCall⟩ := (plain_derive l).loaded parties.pc parties.next.stack parties.next.live h second
  obtain ⟨_,_,grant,run⟩ := a.run
  have cells := run.result.outcome
  rw [parties.derive.ptr] at cells
  have derived : Retains W s w.out := by
    apply deriveCall.next
    intro q hit
    have free := h.separate q hit
    exact read8_of_cell q (cells.outside q (fun z => free.stack (grant.stack.2 _ z))
      (fun _ z => free.held (.inr (space.keys.2 _ z))))
  unfold KdfStates.visits
  refine ⟨((one.append two).append three).append
    (Loaded.single (b := .test .derived) (run.result.pc.trans parties.derive.back) derived),?_⟩
  exact derived.via (Derive.branch run l s.rip parties.derive.back exit).2.2.2.1

end Discv5.OnWhoareyou.X86_64
