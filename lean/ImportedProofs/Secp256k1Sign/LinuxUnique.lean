import ImportedProofs.Secp256k1Sign.LinuxLinked

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Discv5.Reseed.RISCV64 (UserDecodeProfile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {I : Type} {images : Images I} {m : RegisterMachine}

theorem Checked.decode_at (cert : Checked images) {r : I} {s : CPU} {op : Op}
    (profile : UserDecodeProfile m) (loaded : Loaded images s.mem)
    (fetched : images.fetch r s = some op) :
    ∃ ast, decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
      callerInstruction (op.width, ast) = some op := by
  let off := (s.pc - images.address r).toNat
  have atPC : s.pc = images.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have d : ∃ localOp, images.decode r off = some localOp := by
    unfold Images.fetch at fetched
    obtain ⟨found, h, _⟩ := Option.bind_eq_some_iff.mp fetched
    exact ⟨found, h⟩
  obtain ⟨localOp, h⟩ := d
  have same : localOp = op := Option.some.inj ((images.fetch_loaded loaded atPC
    (s.pc - images.address r).isLt h).symm.trans fetched)
  subst localOp
  obtain ⟨site⟩ := images.decoded_bytes h
  have member : site.bytes ∈ images.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have code := loaded.bytes r
  have certificate := cert.decode r m profile _ (DecodedBytes.live_chunk site code).1
  have packed := cert.packed r _ member
  exact certified_packed_chunk_fetched site code atPC packed certificate

theorem Checked.fetch_unique (cert : Checked images) {r q : I} {s : CPU} {op next : Op}
    (profile : UserDecodeProfile m) (loaded : Loaded images s.mem)
    (first : images.fetch r s = some op) (second : images.fetch q s = some next) :
    op = next := by
  obtain ⟨ast,one,decoded⟩ := cert.decode_at profile loaded first
  obtain ⟨ast',two,decoded'⟩ := cert.decode_at profile loaded second
  have eq := Option.some.inj (one.symm.trans two)
  have width := congrArg Prod.fst eq
  have inst : ast = ast' := by
    have h := congrArg Prod.snd eq
    simp only at h
    cases h
    rfl
  change op.width = next.width at width
  rw [width,inst] at decoded
  exact Option.some.inj (decoded.symm.trans decoded')

theorem Checked.unique (cert : Checked images) {s t u : CPU} {xs ys : List (List Access)}
    (profile : UserDecodeProfile m) (loaded : Loaded images s.mem)
    (one : Replay images s xs t) (two : Replay images s ys u)
    (done : ∀ r op, images.fetch r t ≠ some op) (last : ∀ r op, images.fetch r u ≠ some op) :
    xs = ys ∧ t = u := by
  induction one generalizing ys with
  | nil =>
    cases two with
    | nil => exact ⟨rfl,rfl⟩
    | step fetch _ _ => exact (done _ _ fetch).elim
  | @step s t r op events fetch permit tail ih =>
    cases two with
    | nil => exact (last _ _ fetch).elim
    | step other _ rest =>
      cases cert.fetch_unique profile loaded fetch other
      obtain ⟨rfl,eq⟩ := ih (loaded.after_step permit) rest done
      exact ⟨rfl,eq⟩

end Discv5.IDSign.RISCV64.Linux
