import FlagSpecCert

/-!
# EmitGoldenVectors — Executable 3-Way Semantic-Fidelity Exporter

Run with:
`lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean`
from inside `lean/` to emit strictly LF-normalized `../artifacts/golden_vectors.json`
and `../artifacts/golden_vectors.json.sha256`.
-/

open FlagSpecCert.GoldenVectors

def main : IO Unit := do
  if !verifySha256Nist then
    throw (IO.userError "Pure-Init SHA-256 NIST self-test failed")
  let jsonStr := goldenVectorsJson
  let digest := sha256Hex jsonStr
  let artifactsDir : System.FilePath := System.FilePath.mk ".." / "artifacts"
  IO.FS.createDirAll artifactsDir
  let jsonPath := artifactsDir / "golden_vectors.json"
  let shaPath := artifactsDir / "golden_vectors.json.sha256"
  IO.FS.writeBinFile jsonPath jsonStr.toUTF8
  let shaLine := digest ++ "  golden_vectors.json\n"
  IO.FS.writeBinFile shaPath shaLine.toUTF8
  IO.println s!"Wrote {goldenVectors.length} golden vectors to {jsonPath} (sha256={digest})"
