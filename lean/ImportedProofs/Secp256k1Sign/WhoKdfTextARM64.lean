import ImportedProofs.Secp256k1Sign.WhoTextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 650000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


open Discv5.SendMessage (Within)
open Discv5.Copy.ARM64 (destination size)
open Crypto.Baseline (Region)

theorem Retains.copy {tr} {dst : Region} (text : Retains W s u)
    (entry : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u v tr)
    (ptr : destination u = dst.base) (width : size u = dst.bytes)
    (valid : dst.Valid) (apart : ∀ q, W q → ¬dst.Contains q) :
    Retains W s v := by
  apply text.next
  intro q hit
  apply (_root_.ARM64.discv5_copy.equal.memorySafety u v tr entry run).2.1
  rintro ⟨n,hn,eq⟩
  rw [width] at hn
  rw [ptr] at eq
  apply apart q hit
  rw [eq]
  exact caller_region_contains_offset _ valid _ hn

theorem Retains.party {d tr} (text : Retains W s u) (h : TextLoans W l s i)
    (space : Loan i j) (site : PartyCall l s i j d u)
    (entry : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u v tr) :
    Retains W s v := by
  have dst := (Party.room space d).1
  exact text.copy (dst := d.dst i) entry run site.dst (site.len.trans (Party.width i d).symm)
    dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))

def KdfStates.visits (w : KdfStates) (l : LinkLayout) (t : State) :=
  enter l .copyLocal t ++ enter l .copyRemote w.first ++ enter l .derive w.second ++
    [(.test .derived,w.out)]

attribute [local irreducible] Loaded Retains enter

theorem KdfPath.loaded {K w} (a : KdfPath l K s i idx pt t w)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (w.visits l t) ∧ Retains W s (derivedState l w.out) := by
  have start := a.copies.start
  have parties := a.copies.copies
  have space := loan start.valid start.matched
  obtain ⟨one,localCall⟩ := (plain_copy_local l).loaded start.pc text
  have first := localCall.party h space parties.first.call parties.first.entry parties.first.ran
  obtain ⟨two,remoteCall⟩ := (plain_copy_remote l).loaded parties.first.pc first
  have second := remoteCall.party h space parties.call parties.entry parties.ran
  obtain ⟨three,deriveCall⟩ := (plain_derive l).loaded parties.pc second
  obtain ⟨_,grant,run⟩ := a.run
  have cells := run.result.outcome
  rw [parties.derive.ptr] at cells
  have derived : Retains W s w.out := by
    apply deriveCall.next
    intro q hit
    have free := h.separate q hit
    exact cells.outside q (fun z => free.stack (grant.stack.2 _ z))
      (fun _ z => free.held (.inr (space.keys.2 _ z)))
  unfold KdfStates.visits
  refine ⟨((one.append two).append three).append
    (Loaded.single (b := .test .derived) (run.result.pc.trans parties.derive.back) derived),?_⟩
  exact derived.setPC (Derive.branch run l s.pc parties.derive.back)

end Discv5.OnWhoareyou.ARM64
